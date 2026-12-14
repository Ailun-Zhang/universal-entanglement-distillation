module

public import UniversalDistillation.Pauli
public import UniversalDistillation.Accounting
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# Prefix lengths for a realized sequence of logical tile sizes

Each tile uses one bit for the zero/nonzero marker and two bits per logical
Bell pair on a nonzero label. The product bound is stated on the dependent
type of complete label sequences. No stochastic model on strings is used.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace UniversalDistillation
namespace Prefix
open Finset Pauli

def bits {k : ℕ} (e : Label k) : ℕ :=
  if e = 0 then 1 else 2*k+1

theorem alphabet_size (k : ℕ) : Fintype.card (Label k) = 2^(2*k) := by
  simp only [Label,Bit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [← pow_add,two_mul]

theorem kraft_tile (k : ℕ) :
    (∑ e : Label k, (1:ℝ)/2^(bits e)) = 1-1/(2:ℝ)^(2*k+1) := by
  have he : (fun e : Label k => (1:ℝ)/2^(bits e)) =
      fun e => 1/(2:ℝ)^(2*k+1) +
        if e = 0 then (1/2 - 1/(2:ℝ)^(2*k+1)) else 0 := by
    funext e
    by_cases h : e = 0
    · simp only [bits,h,↓reduceIte,pow_one]
      ring
    · simp [bits,h]
  rw [he, sum_add_distrib,sum_const,Finset.card_univ,nsmul_eq_mul,alphabet_size]
  simp only [sum_ite_eq',mem_univ,↓reduceIte,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ]
  field_simp
  ring

variable {I : Type*} [Fintype I] [DecidableEq I]

def length (k : I → ℕ) (w : ∀ i, Label (k i)) := ∑ i, bits (w i)

theorem kraft (k : I → ℕ) :
    (∑ w : ∀ i, Label (k i), (1:ℝ)/2^(length k w)) ≤ 1 := by
  have h := Fintype.prod_sum (κ := fun i => Label (k i))
    (fun i e => (1:ℝ)/2^(bits e))
  have hp : (∏ i, ∑ e : Label (k i), (1:ℝ)/2^(bits e)) ≤ 1 := by
    apply prod_le_one₀
    · exact fun i _ => sum_nonneg (fun _ _ => by positivity)
    · intro i _
      rw [kraft_tile]
      exact sub_le_self _ (by positivity)
  rw [h] at hp
  simpa only [length,prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum] using hp

theorem list_size (k : I → ℕ) (c : ℕ)
    (S : Finset (∀ i, Label (k i))) (h : ∀ w ∈ S, length k w ≤ c) :
    (S.card : ℝ) ≤ 2^c := by
  have h1 : (S.card:ℝ) * (1/(2:ℝ)^c) ≤
      ∑ w ∈ S, (1:ℝ)/2^(length k w) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro w hw
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (h w hw))
  have h2 : (∑ w ∈ S, (1:ℝ)/2^(length k w)) ≤ 1 := by
    refine le_trans ?_ (kraft k)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have h3 := h1.trans h2
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at h3
  exact h3

/-- A length-c list can be charged to s fresh stabilizer checks. -/
theorem list_error (k : I → ℕ) (c : ℕ) (S : Finset (∀ i, Label (k i)))
    (h : ∀ w ∈ S, length k w ≤ c)
    {M s : ℕ} (hM : 0 < M) (hs : s ≤ M)
    {η : ℝ} (hcost : (2:ℝ)^c ≤ η*2^s) :
    (S.card:ℝ)*escape M s ≤ η := by
  refine le_trans (mul_le_mul_of_nonneg_left (escape_bound hM hs) (Nat.cast_nonneg S.card)) ?_
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact (list_size k c S h).trans hcost

end Prefix
end UniversalDistillation
