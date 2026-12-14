module

public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Phase averaging on disjoint translates

An ergodic one-site shift can have a nonergodic nth power. We take n
groups of a disjoint n-site blocks, leaving one site between successive
groups. The von Neumann theorem is applied to the nth power. Summing
the n residues removes all its extra fixed vectors.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter
open scoped Topology

open Function
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (U : E →ₗᵢ[ℝ] E)

def shift (n : ℕ) : E →L[ℝ] E := U.toContinuousLinearMap ^ n

private theorem shift_zero (v : E) : shift U 0 v = v := by
  rw [shift,pow_zero,one_apply_eq_self]

private theorem shift_add (a b : ℕ) (v : E) :
    shift U (a+b) v = shift U a (shift U b v) := by
  simp only [shift,pow_add,mul_apply_eq_comp]

private theorem shift_succ (a : ℕ) (v : E) :
    shift U (a+1) v = U (shift U a v) := by
  rw [shift,pow_succ',mul_apply_eq_comp]
  rfl

private theorem shift_distance (n : ℕ) (v w : E) :
    dist (shift U n v) (shift U n w) = dist v w := by
  induction n with
  | zero => rw [shift_zero,shift_zero]
  | succ n ih => rw [shift_succ,shift_succ,U.dist_map,ih]

private theorem shift_contract (n : ℕ) : ‖shift U n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := shift_distance U n x 0
  simpa using h.le

private theorem shift_inner {w : E} (hw : U w = w) (n : ℕ) (v : E) :
    inner ℝ (shift U n v) w = inner ℝ v w := by
  induction n with
  | zero => rw [shift_zero]
  | succ n ih =>
    have h := U.inner_map_map (shift U n v) w
    rw [hw] at h
    rw [shift_succ,h,ih]

private theorem shift_multiple (n a : ℕ) (v : E) :
    (shift U n)^[a] v = shift U (a*n) v := by
  induction a with
  | zero => simp [shift_zero]
  | succ a ih =>
    rw [Function.iterate_succ_apply',ih,Nat.succ_mul,add_comm,shift_add]

def stride (n a : ℕ) (v : E) := birkhoffAverage ℝ (shift U n) id a v

def grouped (n a : ℕ) (v : E) :=
  (n:ℝ)⁻¹ • ∑ g ∈ range n, shift U (g*(a*n+1)) (stride U n a v)

def offset (n a : ℕ) (p : Fin n × Fin a) := p.1.val*(a*n+1) + p.2.val*n

/-- The vector in the convergence theorem is exactly the average over
the disjoint starts in the construction. -/
theorem grouped_formula (n a : ℕ) (v : E) :
    grouped U n a v = ((n:ℝ)*a)⁻¹ • ∑ p : Fin n × Fin a, shift U (offset n a p) v := by
  rw [Fintype.sum_prod_type,grouped]
  simp only [offset,shift_add,stride,birkhoffAverage,birkhoffSum,id_eq,shift_multiple,
    map_smul,map_sum,Finset.sum_range]
  rw [← Finset.smul_sum,smul_smul,mul_inv]

variable [CompleteSpace E]

private theorem stride_limit (n : ℕ) (v : E) :
    ∃ w, shift U n w = w ∧ Tendsto (fun a => stride U n a v) atTop (𝓝 w) := by
  let V := shift U n
  let q := (V.toLinearMap.eqLocus (1 : E →L[ℝ] E).toLinearMap).orthogonalProjectionOnto v
  exact ⟨q.val,q.property,V.tendsto_birkhoffAverage_orthogonalProjection (shift_contract U n) v⟩

/-- A centered local observable has zero inner product with every
one-step invariant vector. No such condition is imposed on the nth power. -/
theorem grouped_ergodic (n : ℕ) (v : E)
    (hc : ∀ z : E, U z = z → inner ℝ v z = 0) :
    Tendsto (fun a => grouped U n a v) atTop (𝓝 0) := by
  obtain ⟨w,hw,hlim⟩ := stride_limit U n v
  let z := ∑ g ∈ range n, shift U g w
  have hz : U z = z := by
    have h := sum_range_sub (fun g => shift U g w) n
    simp only [sum_sub_distrib,shift_succ,hw,shift_zero,sub_self] at h
    unfold z
    rw [map_sum]
    exact sub_eq_zero.mp h
  have hwz : inner ℝ w z = 0 := by
    have h0 (a : ℕ) : inner ℝ (stride U n a v) z = 0 := by
      simp only [stride,birkhoffAverage,birkhoffSum,id_eq,real_inner_smul_left,sum_inner,
        shift_multiple,shift_inner U hz,hc z hz,sum_const_zero,mul_zero]
    have hh := hlim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr (fun a => (h0 a).symm))
  have hz0 : z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change inner ℝ (∑ g ∈ range n, shift U g w) z = 0
    rw [sum_inner]
    exact sum_eq_zero (fun g _ => (shift_inner U hz g w).trans hwz)
  have hstep (g a : ℕ) : shift U (g*(a*n+1)) w = shift U g w := by
    have hpow : shift U (g*a*n) w = w := by
      rw [← shift_multiple]
      exact Function.iterate_fixed hw (g*a)
    rw [mul_add,mul_one,← mul_assoc,add_comm,shift_add,hpow]
  have ht (g : ℕ) (_ : g ∈ range n) :
      Tendsto (fun a => shift U (g*(a*n+1)) (stride U n a v)) atTop
        (𝓝 (shift U g w)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with a ha
    rw [← hstep g a,shift_distance]
    exact ha
  have hf := (tendsto_finsetSum (range n) ht).const_smul (n:ℝ)⁻¹
  change Tendsto (fun a => grouped U n a v) atTop (𝓝 ((n:ℝ)⁻¹ • z)) at hf
  simpa only [hz0,smul_zero] using hf

end Delivery
end UniversalDistillation
