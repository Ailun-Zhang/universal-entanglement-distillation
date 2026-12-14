module

public import UniversalDistillation.ExponentialNoise

/-!
# The diagonal filter inequality and the bypass charge

The positive-semidefinite comparison after singular-value reduction
is expressed as its quadratic form on an arbitrary complex vector.
The basis changes, branch decomposition and physical replacement model
are external inputs.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace LastFault
open Finset Real Filter
open scoped Topology

/-- After the singular-value reduction, g are the squared singular
values, d is the number of indices and X is a test vector reshaped
into its two indices. The rank-one term is supported on the diagonal. -/
theorem diagonal_form {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (g : I → ℝ) (hg : ∀ i, 0 ≤ g i) (X : I → I → ℂ) :
    (Fintype.card I:ℝ)*‖∑ i, (√(g i):ℂ)*X i i‖^2 ≤
      ∑ i, ∑ j, ((Fintype.card I:ℝ)*(∑ a, g a)+g i-g j)*‖X i j‖^2 := by
  let d := (Fintype.card I : ℝ)
  let t := ∑ a, g a
  have ht : 0 ≤ t := sum_nonneg (fun i _ => hg i)
  have hd : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have h1 (i j : I) : 0 ≤ d*t+g i-g j := by
    have hj : g j ≤ t := single_le_sum (fun a _ => hg a) (mem_univ j)
    linarith only [hj,hg i,le_mul_of_one_le_left ht hd]
  have h2 (i : I) : d*t*‖X i i‖^2 ≤ ∑ j, (d*t + g i-g j)*‖X i j‖^2 := by
    have h := single_le_sum
      (f := fun j => (d*t + g i-g j)*‖X i j‖^2)
      (fun j _ => mul_nonneg (h1 i j) (sq_nonneg _)) (mem_univ i)
    simpa only [add_sub_cancel_right] using h
  have h3 := Phase.product_overlap (fun i => (√(g i):ℂ)) (fun i => X i i)
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hg _)] at h3
  have h4 := sum_le_sum (s := univ) (fun i _ => h2 i)
  rw [← Finset.mul_sum,mul_assoc] at h4
  exact le_trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) h4

/-- The weighted bypass allowance follows from the single-wire inequality
3S ≤ F + 4F' after summing at each wire and using both risk caps. Here
F' is the comparison failure mass for a completely replaced input wire. -/
theorem bypass_five_thirds {H I : Type*} [Fintype H] [Fintype I]
    (S F : H → ℝ) (alt : I → H → ℝ) (B : H → ℕ) (uses : I → H → Bool)
    {ε : ℝ} (count : ∀ t, (B t:ℝ) = ∑ i, if uses i t then (1:ℝ) else 0)
    (leaf : ∀ i t, 3*(if uses i t then S t else 0) ≤ F t + 4*alt i t)
    (risk : (∑ t, F t) ≤ ε) (other : ∀ i, (∑ t, alt i t) ≤ ε) :
    yieldMass S B ≤ (5/3:ℝ)*Fintype.card I*ε := by
  have h (i : I) : (∑ t, if uses i t then S t else 0) ≤ (5/3:ℝ)*ε := by
    have h1 := sum_le_sum (s := univ) (fun t _ => leaf i t)
    rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum] at h1
    linarith only [h1,risk,other i]
  have hu := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hu
  simp only [yieldMass,count,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  exact hu.trans_eq (by ring)

end LastFault
end UniversalDistillation
