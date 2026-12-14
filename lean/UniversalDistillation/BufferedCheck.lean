module

public import UniversalDistillation.Pivot
public import UniversalDistillation.Rolling

/-!
# Confirmed packets with multiple admissible closing syndromes

The first test accepts a set W of possible opening syndromes.
Only nonzero residuals can produce a bad output. Each such residual is
checked by the fresh pivot procedure, with independent readout noise
as in that procedure. All counting is on the original binary labels.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Buffered
open Finset Real Filter
open scoped Topology

open Pauli Hashing

variable {M q k : ℕ}

private theorem alphabet (d : ℕ) : Fintype.card (Label d) = 4^d := by
  rw [Prefix.alphabet_size,pow_mul]
  norm_num

private theorem sum_residual (F : Pivot.Readout) (r k : ℕ) :
    (∑ z : Label k, Pivot.falseAccept F r k z) ≤ ((4:ℝ)^k-1)/2^r := by
  have hh := sum_le_sum (s := univ.erase (0 : Label k))
    (fun z _ => Pivot.sequential F r k z)
  rw [sum_erase_eq_sub (mem_univ _),Pivot.ideal_safe,sub_zero,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,alphabet,
    Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 4)),Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat,← mul_div_assoc,mul_one] at hh
  exact hh

def test (split : Label M ≃ Label q × Label k) (W : Finset (Label q))
    (F : Pivot.Readout) (r : ℕ) (z : Label M) :=
  if (split z).1 ∈ W then Pivot.falseAccept F r k (split z).2 else 0

theorem filtered_count (split : Label M ≃ Label q × Label k) (W : Finset (Label q))
    (F : Pivot.Readout) (r : ℕ) :
    (∑ z, test split W F r z) ≤ W.card*(((4:ℝ)^k-1)/2^r) := by
  let f := fun z : Label q × Label k => if z.1 ∈ W then Pivot.falseAccept F r k z.2 else 0
  change ∑ z, f (split z) ≤ _
  rw [Equiv.sum_comp split f,Fintype.sum_prod_type]
  have he (y : Label q) : (∑ z, f (y,z)) =
      if y ∈ W then ∑ z, Pivot.falseAccept F r k z else 0 := by
    by_cases hy : y ∈ W <;> simp [f,hy]
  simp only [he,← sum_filter]
  rw [show (univ.filter (fun y => y ∈ W)) = W by ext y; simp,
      sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_residual F r k) (Nat.cast_nonneg _)

/-- The exact count includes both subtractions of one. -/
theorem list_bound (split : Label M ≃ Label q × Label k) (hz : split 0 = 0)
    (W : Finset (Label q)) (F : Pivot.Readout) (r : ℕ)
    (hM : 0 < M) {x : Label M} (hx : x ≠ 0) :
    (∑ U : Shuffle M, test split W F r (U.perm x))/Fintype.card (Shuffle M) ≤
      (W.card:ℝ)*(4^k-1)/(((4:ℝ)^M-1)*2^r) := by
  have h := uniform_difference hx (test split W F r)
  have hzero : test split W F r 0 = 0 := by simp [test,hz,Pivot.ideal_safe]
  rw [pow_mul,show (2:ℝ)^2=4 by norm_num,hzero,sub_zero] at h
  have hc : 0 < (Fintype.card (Shuffle M):ℝ) := by positivity
  have hd := Rolling.denominator hM
  have he := filtered_count split W F r
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ hc]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at he
  linarith only [congrArg (fun a : ℝ => a*2^r) h,
    mul_le_mul_of_nonneg_left he hc.le]

theorem scalar (hM : 0 < M) (hk : M = q+k) (W r : ℕ) (hr : W ≤ 2^r) :
    (W:ℝ)*(4^k-1)/(((4:ℝ)^M-1)*2^r) ≤ 1/(4:ℝ)^q := by
  have hD := Rolling.denominator hM
  have hh : (W:ℝ) ≤ 2^r := by exact_mod_cast hr
  have hp : (1:ℝ) ≤ 4^q := one_le_pow₀ (by norm_num)
  have hc : 0 ≤ (4:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  rw [div_le_div_iff₀ (by positivity) (by positivity),hk,pow_add,one_mul]
  linarith only [mul_le_mul_of_nonneg_right hh
    (mul_nonneg hc (by positivity : 0 ≤ (4:ℝ)^q)),
    mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (2:ℝ)^r)]

theorem packet_safety (split : Label M ≃ Label q × Label k) (hz : split 0 = 0)
    (W : Finset (Label q)) (F : Pivot.Readout) (r : ℕ)
    (hM : 0 < M) (hk : M = q+k) (hr : W.card ≤ 2^r) (x : Label M) :
    (∑ U : Shuffle M, test split W F r (U.perm x))/Fintype.card (Shuffle M)
      ≤ 1/(4:ℝ)^q := by
  by_cases hx : x = 0
  · have he (U : Shuffle M) : test split W F r (U.perm x) = 0 := by
      rw [hx,fixed_zero]
      simp [test,hz,Pivot.ideal_safe]
    rw [sum_eq_zero (fun U _ => he U),zero_div]
    positivity
  exact (list_bound split hz W F r hM hx).trans (scalar hM hk _ _ hr)

/-- Sixteen packets are permitted without rounding up the risk. -/
theorem sixteen_packets :
    (16:ℝ)*(1/4^12) = 1/(1024:ℝ)^2 := by norm_num

end Buffered
end UniversalDistillation
