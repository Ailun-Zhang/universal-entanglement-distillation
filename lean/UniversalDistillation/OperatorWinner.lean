module

public import UniversalDistillation.Effects

/-!
# From assignment masks to the selected operator tail

The latent pattern POVM is a POVM on the full input block. Factoring a
randomized classical mask after that POVM is an assumption about a fixed
candidate's marginalized experiment. A different full-block POVM is allowed
for every candidate. We never use a common refinement across candidates.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace UniversalDistillation
namespace Effects
open Real Finset Masks
open scoped ComplexOrder

variable {H : Type*} [DecidableEq H]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Marginalized experiment for an individual code, as a matrix inequality. -/
theorem cf_operator {V : Type*} [Fintype V] (P : Plan) (x : V → I → ℝ)
    (E : V → Op H)
    (hx : ∀ v i, x v i ∈ Set.Icc (0:ℝ) 1)
    (hE : ∀ v, (E v).PosSemidef) (hI : (∑ v, E v) = 1) :
    ((1 : Op H) - ∑ z : V × Mask I, exp (score P (x z.1) z.2) •
      (coeff P (x z.1) z.2 • E z.1)).PosSemidef := by
  rw [Fintype.sum_prod_type]
  simp only [smul_smul, ← sum_smul]
  rw [← hI]
  apply erase_selector
  · exact fun v _ => hE v
  · exact fun v _ => mgf P (x v) (hx v)

/-- Matrix analogue of the weighted winner moment. It applies before
choosing an input density operator. A selected history is allowed to be
any subeffect of its fixed-code counterpart. -/
theorem winner_of_masks_psd {J : Type*} [Fintype J] {W : J → Type*}
    [∀ j, Fintype (W j)] (prior : J → ℝ) (P : J → Plan)
    (x : ∀ j, W j → I → ℝ) (E : ∀ j, W j → Op H)
    (A : ∀ j, W j × Mask I → Op H)
    (hp : ∀ j, 0 ≤ prior j) (hs : (∑ j, prior j) ≤ 1)
    (hx : ∀ j v i, x j v i ∈ Set.Icc (0:ℝ) 1)
    (hE : ∀ j v, (E j v).PosSemidef) (hI : ∀ j, (∑ v, E j v) = 1)
    (hd : ∀ j z, (coeff (P j) (x j z.1) z.2 • E j z.1 - A j z).PosSemidef) :
    ((1 : Op H) - ∑ j, prior j •
      (∑ z : W j × Mask I, exp (score (P j) (x j z.1) z.2) • A j z)).PosSemidef :=
  winner_psd (Z := fun j => W j × Mask I) prior
    (fun j z => coeff (P j) (x j z.1) z.2 • E j z.1) A
    (fun j z => score (P j) (x j z.1) z.2) hp hs hd
    (fun j => cf_operator (P j) (x j) (E j) (hx j) (hE j) (hI j))

/-- A single tail budget ξ pays for the chosen code, even if the code
depends on the entire training record. No normalization by the probability
of winning appears anywhere. -/
theorem selected_tail_psd {J : Type*} [Fintype J] {Z : J → Type*}
    [∀ j, Fintype (Z j)] (prior : J → ℝ)
    (A : ∀ j, Z j → Op H) (S : ∀ j, Z j → ℝ) (bad : ∀ j, Z j → Bool)
    (ξ : ℝ) (hξ : 0 ≤ ξ) (hp : ∀ j, 0 ≤ prior j)
    (hA : ∀ j z, (A j z).PosSemidef)
    (hb : ∀ j z, bad j z = true → 1 ≤ ξ * prior j * exp (S j z))
    (hw : ((1 : Op H) - ∑ j, prior j • (∑ z, exp (S j z) • A j z)).PosSemidef) :
    (ξ • (1 : Op H) - ∑ j, ∑ z, if bad j z then A j z else 0).PosSemidef := by
  let T := ∑ j, prior j • (∑ z, exp (S j z) • A j z)
  have h : (ξ • T - ∑ j, ∑ z, if bad j z then A j z else 0).PosSemidef := by
    unfold T
    rw [smul_sum,← sum_sub_distrib]
    apply sum_psd
    intro j _
    rw [smul_sum,smul_sum,← sum_sub_distrib]
    apply sum_psd
    intro z _
    rw [smul_smul,smul_smul]
    cases he : bad j z with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,sub_zero]
      exact (hA j z).smul (mul_nonneg (mul_nonneg hξ (hp j)) (exp_pos _).le)
    | true =>
      simp only [↓reduceIte]
      rw [show (ξ * prior j * exp (S j z)) • A j z - A j z =
        (ξ * prior j * exp (S j z) - 1) • A j z by module]
      exact (hA j z).smul (sub_nonneg.mpr (hb j z he))
  have hw' : (ξ • (1 : Op H) - ξ • T).PosSemidef := by
    rw [← smul_sub]
    exact hw.smul hξ
  simpa only [sub_add_sub_cancel] using hw'.add h

end Effects
end UniversalDistillation
