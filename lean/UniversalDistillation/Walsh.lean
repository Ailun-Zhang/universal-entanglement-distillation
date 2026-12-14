module

public import UniversalDistillation.PhaseProfile

/-!
# The normalized phase Bell ensemble

In the maximally correlated basis the word w has entries χ(w,x) / √(2^K).
Its uniform mixture is diagonal by character orthogonality. The same
identity gives Parseval for arbitrary complex output amplitudes.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset Pauli Hashing

variable {K : ℕ}

def character (w x : Word K) : ℝ :=
  if symp (w,(0 : Word K)) (0,x) = 0 then 1 else -1

private lemma sign_eval (w u x : Word K) :
    1 - 2*disagree (w,u) (0,x) = character w x := by
  simp only [character,disagree,symp,Pi.zero_apply,mul_zero,add_zero]
  split <;> norm_num

theorem character_add (w x y : Word K) :
    character w x * character w y = character w (x+y) := by
  have h : ((0,x+y):Label K) = (0,x) + (0,y) := by
    exact Prod.ext (zero_add (0 : Word K)).symm rfl
  unfold character
  rw [h,symp_right]
  by_cases hx : symp (w,0) (0,x) = 0 <;> by_cases hy : symp (w,0) (0,y) = 0
  · simp [hx,hy]
  · simp [hx,hy]
  · simp [hx,hy]
  · simp [bit_nonzero hx,bit_nonzero hy,show (1:Bit)+1 = 0 by decide]

theorem character_sum (x : Word K) :
    ∑ w : Word K, character w x = if x = 0 then 2^K else 0 := by
  have h := average_sign ((0,x) : Label K)
  rw [Fintype.sum_prod_type,Prefix.alphabet_size] at h
  have hc : Fintype.card (Word K) = 2^K := by
    simp [Word,Bit,ZMod.card]
  simp only [sign_eval,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,hc,
    Nat.cast_pow,Nat.cast_ofNat,Prod.mk_eq_zero, true_and] at h
  rw [two_mul,pow_add] at h
  by_cases hx : x = 0
  · subst x
    simp [character,symp,hc]
  · simp only [hx,↓reduceIte] at h ⊢
    field_simp at h
    simpa using h

/-- Matrix entries of the uniform phase ensemble in the |x,x⟩ basis. -/
theorem phase_diagonal (x y : Word K) :
    ∑ w : Word K, character w x * character w y = if x = y then 2^K else 0 := by
  have h : x+y = 0 ↔ x = y := by
    have hy : y+y = 0 := congrArg Prod.snd (double_zero ((0,y):Label K))
    constructor
    · intro hz
      rw [← add_zero x,← hy,← add_assoc,hz,zero_add]
    · exact fun hxy => hxy.symm ▸ hy
  simp only [character_add,character_sum,h]

def amplitude (z : Word K → ℂ) (w : Word K) : ℂ :=
  ∑ x, (character w x:ℂ) * z x

def intensity (z : Word K → ℂ) (w : Word K) := ‖amplitude z w‖^2 / (2:ℝ)^K

private lemma expand_amplitude (z : Word K → ℂ) (w : Word K) :
    ((‖amplitude z w‖^2 : ℝ):ℂ) =
      ∑ x, ∑ y, ((character w x * character w y : ℝ):ℂ) *
        (z x * (starRingEnd ℂ) (z y)) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',amplitude,map_sum,Finset.sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem parseval (z : Word K → ℂ) : ∑ w, intensity z w = ∑ x, ‖z x‖^2 := by
  simp only [intensity,div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv,div_eq_iff (by positivity)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul]
  simp only [expand_amplitude]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [← Finset.sum_mul,← Complex.ofReal_sum,phase_diagonal]
  rw [sum_eq_single x]
  · simp only [↓reduceIte,Complex.mul_conj',Complex.ofReal_pow]
    ring
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

end Phase
end UniversalDistillation
