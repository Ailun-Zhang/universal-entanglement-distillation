module

public import UniversalDistillation.GroupedShift
public import UniversalDistillation.OptimalRate

/-!
# Variance of repeated capped reports

Run the same n-site instrument on n groups of a disjoint translates.
Distinct outputs have the two-point moments of the translated observable.
The diagonal correction from measuring a random reported length is at
most C²/(na) for reports capped at nC.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open Pauli

abbrev Copies (n a : ℕ) := Fin n × Fin a

/-- Joint classical law of the capped lengths and virtual Bell labels.
The index r denotes a complete leaf of the repeated experiment. -/
structure Repetition (n a C : ℕ) where
  leaves : ℕ
  μ : Fin leaves → ℝ
  positive : ∀ r, 0 ≤ μ r
  total : ∑ r, μ r = 1
  q : Fin leaves → Copies n a → ℕ
  cap : ∀ r i, q r i ≤ n*C
  label : ∀ r i, Label (q r i)

variable {n a C : ℕ} (W : Repetition n a C)

def Repetition.pairs (r : Fin W.leaves) := ∑ i, W.q r i
def Repetition.X (r : Fin W.leaves) (i : Copies n a) := (W.q r i : ℝ)/n
def Repetition.average (r : Fin W.leaves) := (W.pairs r:ℝ)/(n*((n:ℝ)*a))
def Repetition.variance (z : ℝ) := ∑ r, W.μ r*(W.average r-z)^2

def Repetition.covariance (z : ℝ) (i j : Copies n a) :=
  ∑ r, W.μ r * ((W.X r i-z)*(W.X r j-z))

private theorem center_sum (hn : 0 < n) (ha : 0 < a) (z : ℝ) (r : Fin W.leaves) :
    ∑ i, (W.X r i-z) = ((n:ℝ)*a)*(W.average r-z) := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have ha' := Nat.cast_pos (α := ℝ) |>.mpr ha
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp only [Repetition.X,Repetition.average,Repetition.pairs,Copies,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_sum,div_eq_mul_inv,← Finset.sum_mul]
  field_simp

private theorem variance_sum (hn : 0 < n) (ha : 0 < a) (z : ℝ) :
    ((n:ℝ)*a)^2 * W.variance z = ∑ i, ∑ j, W.covariance z i j := by
  have h (r : Fin W.leaves) : ((n:ℝ)*a)^2 * (W.μ r*(W.average r-z)^2) =
      ∑ i, ∑ j, W.μ r*((W.X r i-z)*(W.X r j-z)) := by
    rw [mul_left_comm,← mul_pow,← center_sum W hn ha,sq,Finset.sum_mul_sum,Finset.mul_sum]
    simp only [Finset.mul_sum]
  simp only [Repetition.variance,Finset.mul_sum,h,Repetition.covariance]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

private theorem diagonal_bound (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ C)
    (i : Copies n a) : W.covariance z i i ≤ (C:ℝ)^2 := by
  have hq (r : Fin W.leaves) : W.X r i ≤ C := by
    rw [Repetition.X,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
    exact_mod_cast W.cap r i
  have hb (r : Fin W.leaves) : |W.X r i-z| ≤ C := by
    have h0 : 0 ≤ W.X r i := by unfold Repetition.X; positivity
    exact abs_le.mpr ⟨by linarith only [h0,hz'],by linarith only [hq r,hz]⟩
  have he : (∑ r, W.μ r*(C:ℝ)^2) = (C:ℝ)^2 := by rw [← Finset.sum_mul,W.total,one_mul]
  refine le_trans (sum_le_sum ?_) he.le
  intro r _
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hb r) 2
  rw [sq_abs,sq] at hsq
  exact mul_le_mul_of_nonneg_left hsq (W.positive _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : E →ₗᵢ[ℝ] E) (v : E)

def Repetition.moments (z : ℝ) : Prop :=
  ∀ i j : Copies n a, i ≠ j → W.covariance z i j =
    inner ℝ (shift U (offset n a i) v) (shift U (offset n a j) v)

theorem variance_bound (hn : 0 < n) (ha : 0 < a) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ C)
    (h : W.moments U v z) :
    W.variance z ≤ ‖grouped U n a v‖^2 + (C:ℝ)^2 / (n*(a:ℝ)) := by
  let y := fun i : Copies n a => shift U (offset n a i) v
  let L := (n:ℝ)*a
  have hl : 0 < L := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr ha)
  have hc (i j : Copies n a) : W.covariance z i j ≤
      inner ℝ (y i) (y j) + if i = j then (C:ℝ)^2 else 0 := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact (diagonal_bound W hn hz hz' i).trans
        (le_add_of_nonneg_left real_inner_self_nonneg)
    · rw [ite_eq_right he,add_zero]
      exact (h i j he).le
  have hs := sum_le_sum (s := univ)
    (fun i _ => sum_le_sum (s := univ) (fun j _ => hc i j))
  have ht : (∑ i : Copies n a, ∑ j : Copies n a,
      (inner ℝ (y i) (y j) + if i = j then (C:ℝ)^2 else 0)) =
      ‖∑ i, y i‖^2 + L*(C:ℝ)^2 := by
    simp only [sum_add_distrib,← inner_sum,← sum_inner,real_inner_self_eq_norm_sq,
      sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul,
      Copies,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,L]
  rw [ht,← variance_sum W hn ha] at hs
  rw [grouped_formula,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hl.le)]
  change W.variance z ≤ (L⁻¹ * ‖∑ i, y i‖)^2 + (C:ℝ)^2/L
  change L^2 * W.variance z ≤ _ at hs
  field_simp
  linarith only [hs]

variable [CompleteSpace E]

theorem variance_zero {n C : ℕ} (hn : 0 < n) (R : ∀ a, Repetition n a C)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ C)
    (hc : ∀ w, U w = w → inner ℝ v w = 0)
    (h : ∀ a, (R a).moments U v z) :
    Tendsto (fun a => (R a).variance z) atTop (𝓝 0) := by
  have h1 := (grouped_ergodic U n v hc).norm.pow 2
  have ht : Tendsto (fun a : ℕ => (n:ℝ)*a) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (Nat.cast_pos.mpr hn)
  have h2 := (tendsto_const_nhds (x := (C:ℝ)^2)).div_atTop ht
  have hh := h1.add h2
  simp only [norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · exact Eventually.of_forall fun a => sum_nonneg fun r _ =>
      mul_nonneg ((R a).positive _) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with a ha
    exact variance_bound (R a) U v hn ha hz hz' (h a)

end Delivery
end UniversalDistillation
