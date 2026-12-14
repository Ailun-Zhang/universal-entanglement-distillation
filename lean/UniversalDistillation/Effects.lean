module

public import UniversalDistillation.Masks
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.Module

/-!
# Positive effects and selection

All matrices act on one common finite-dimensional complex input space.
For a given code there is a full-block POVM indexed by potential records.
Different codes can have arbitrary, mutually noncommuting POVMs. The winner
subeffects need only be dominated by their respective counterfactual effects.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace UniversalDistillation
namespace Effects
open Real Finset Masks
open scoped ComplexOrder

abbrev Op (H : Type*) := Matrix H H ℂ

section
variable {H : Type*}

theorem sum_psd {J : Type*} (s : Finset J)
    {f : J → Op H} (h : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  exact (Matrix.PosSemidef.addSubmonoid H ℂ).sum_mem h

/-- Erasing a choice function in [0,1] is valid in the positive cone.
The corresponding inequality therefore holds for every input state. -/
theorem erase_selector {J : Type*} (s : Finset J)
    (E : J → Op H) (c : J → ℝ)
    (hE : ∀ i ∈ s, (E i).PosSemidef) (hc : ∀ i ∈ s, c i ≤ 1) :
    ((∑ i ∈ s, E i) - ∑ i ∈ s, c i • E i).PosSemidef := by
  rw [← sum_sub_distrib]
  apply sum_psd
  intro i hi
  rw [show E i - c i • E i = (1-c i) • E i by module]
  exact (hE i hi).smul (sub_nonneg.mpr (hc i hi))

/-- The positive effects of individual logical error patterns need not
be orthogonal projectors. -/
theorem compare_weights {J : Type*} (s : Finset J)
    (E : J → Op H) (f g : J → ℝ)
    (hE : ∀ i ∈ s, (E i).PosSemidef) (h : ∀ i ∈ s, f i ≤ g i) :
    ((∑ i ∈ s, g i • E i) - ∑ i ∈ s, f i • E i).PosSemidef := by
  rw [← sum_sub_distrib]
  apply sum_psd
  intro i hi
  rw [← sub_smul]
  exact (hE i hi).smul (sub_nonneg.mpr (h i hi))

variable [DecidableEq H]

/-- Finite-dimensional secant inequality for a normalized effect family.
It expresses the kept-group moment in terms of its mean bad fraction. -/
theorem kept_secant {J : Type*} [Fintype J]
    (E : J → Op H) (z : J → ℝ) (l : ℝ)
    (hE : ∀ i, (E i).PosSemidef) (hs : (∑ i, E i) = 1)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    ((1 : Op H) + (exp l - 1) • (∑ i, z i • E i) -
       ∑ i, exp (l*z i) • E i).PosSemidef := by
  have h := compare_weights univ E (fun i => exp (l*z i)) (fun i => 1+(exp l-1)*z i)
     (fun i _ => hE i) (fun i _ => secant (hz i).1 (hz i).2 l)
  simpa only [add_smul,one_smul,mul_smul,sum_add_distrib,hs,smul_sum] using h

/-- The single-group assignment inequality in positive-semidefinite order. -/
theorem assignment {J : Type*} [Fintype J] (P : Plan)
    (E : J → Op H) (z : J → ℝ)
    (hE : ∀ i, (E i).PosSemidef) (hs : (∑ i, E i) = 1)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    let Z := ∑ i, z i • E i
    let A := ∑ i, exp (P.rate*z i) • E i
    ((1 : Op H) - (P.q • A +
      P.p • ((1 : Op H) - ((1-exp (-P.θ))/2) • Z) +
      (1-P.q-P.p) • (1 : Op H))).PosSemidef := by
  have hk : P.q*(exp P.rate - 1) = P.p*((1-exp (-P.θ))/2) := by
    have h := bernoulli_factor P.p_pos.le P.q_pos P.tilt.le 1
    unfold factor at h
    unfold Plan.rate
    linarith only [h]
  have h := (kept_secant E z P.rate hE hs hz).smul P.q_pos.le
  dsimp
  refine Eq.mp (congrArg Matrix.PosSemidef ?_) h
  rw [smul_sub,smul_add,← mul_smul,hk]
  module

/-- Expanding the flag restriction and the prior gives a sum of positive
effects, with no products between effects from distinct candidates. -/
theorem winner_psd {J : Type*} [Fintype J] {Z : J → Type*} [∀ j, Fintype (Z j)]
    (prior : J → ℝ) (F A : ∀ j, Z j → Op H) (s : ∀ j, Z j → ℝ)
    (hp : ∀ j, 0 ≤ prior j) (hs : (∑ j, prior j) ≤ 1)
    (hd : ∀ j z, (F j z - A j z).PosSemidef)
    (hm : ∀ j, ((1 : Op H) - ∑ z, exp (s j z) • F j z).PosSemidef) :
    ((1 : Op H) - ∑ j, prior j • (∑ z, exp (s j z) • A j z)).PosSemidef := by
  have hj : ∀ j, ((1 : Op H) - ∑ z, exp (s j z) • A j z).PosSemidef := by
    intro j
    have hd' : ((∑ z, exp (s j z) • F j z) - ∑ z, exp (s j z) • A j z).PosSemidef := by
      rw [← sum_sub_distrib]
      apply sum_psd
      intro z _
      rw [← smul_sub]
      exact (hd j z).smul (exp_pos _).le
    simpa only [sub_add_sub_cancel] using (hm j).add hd'
  have hsum : (∑ j, prior j • ((1 : Op H) - ∑ z, exp (s j z) • A j z)).PosSemidef :=
    sum_psd univ fun j _ => (hj j).smul (hp j)
  have hleft : ((1 - ∑ j, prior j) • (1 : Op H)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr hs)
  have ht := hleft.add hsum
  simp only [smul_sub,sum_sub_distrib,← sum_smul,sub_smul,one_smul,sub_add_sub_cancel] at ht
  exact ht

end
end Effects
end UniversalDistillation
