module

public import UniversalDistillation.Split
public import UniversalDistillation.Selection
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Independent test assignments for one fixed candidate

The four outcomes are data, disagreement, agreement, and testing another
candidate. The vector of potential bad fractions has an arbitrary law.
Only the assignments and the one-bit tests are randomized independently
conditional on that vector. This representation is used separately for
each candidate, before restricting to histories selecting that candidate.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace UniversalDistillation
namespace Masks
open Real Finset

/-- Parameters for the assignment of one group. -/
structure Plan where
  p : ℝ
  q : ℝ
  θ : ℝ
  p_pos : 0 < p
  q_pos : 0 < q
  pq : p+q ≤ 1
  tilt : 0 < θ

def Plan.rate (P : Plan) : ℝ := exponent P.p P.q P.θ

lemma Plan.rate_pos (P : Plan) : 0 < P.rate := by
  have h : 0 < 1 - exp (-P.θ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos P.tilt))
  unfold Plan.rate exponent
  apply Real.log_pos
  exact lt_add_of_pos_right _ (div_pos (mul_pos P.p_pos h)
    (mul_pos (by norm_num) P.q_pos))

/-- Explicit real-valued coefficients keep the order of selection and
conditioning visible in the statement. -/
def weight (P : Plan) (x : ℝ) (a : Fin 4) : ℝ :=
  if a = 0 then P.q else
    if a = 1 then P.p * (x/2) else
      if a = 2 then P.p * (1-x/2) else 1-P.p-P.q

def increment (P : Plan) (x : ℝ) (a : Fin 4) : ℝ :=
  if a = 0 then P.rate*x else if a = 1 then -P.θ else 0

theorem weight_nonneg (P : Plan) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) (a : Fin 4) :
    0 ≤ weight P x a := by
  unfold weight
  split_ifs
  · exact P.q_pos.le
  · exact mul_nonneg P.p_pos.le (div_nonneg h.1 (by norm_num))
  · exact mul_nonneg P.p_pos.le (by linarith only [h.2])
  · linarith only [P.pq]

theorem weight_total (P : Plan) (x : ℝ) : ∑ a, weight P x a = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [weight]
  ring

theorem increment_moment (P : Plan) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∑ a, exp (increment P x a) * weight P x a ≤ 1 := by
  apply le_trans _ (bounded_factor_le P.p_pos.le P.q_pos P.tilt.le hx.1 hx.2
    (le_refl (x/2)))
  apply le_of_eq
  rw [Fin.sum_univ_four]
  norm_num [weight,increment,Plan.rate,boundedFactor]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Mask (I : Type*) := I → Fin 4

def kept (x : I → ℝ) (a : Mask I) : ℝ :=
  ∑ i, if a i = 0 then x i else 0

def disagreements (a : Mask I) : ℝ :=
  ∑ i, if a i = 1 then (1:ℝ) else 0

def coeff (P : Plan) (x : I → ℝ) (a : Mask I) : ℝ :=
  ∏ i, weight P (x i) (a i)

def score (P : Plan) (x : I → ℝ) (a : Mask I) : ℝ :=
  P.rate * kept x a - P.θ * disagreements a

omit [DecidableEq I] in
theorem score_exact (P : Plan) (x : I → ℝ) (a : Mask I) :
    score P x a = ∑ i, increment P (x i) (a i) := by
  unfold score kept disagreements
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : a i = 0
  · simp [increment,h]
  · by_cases h' : a i = 1
    · simp [increment,h']
    · simp [increment,h,h']

theorem coeff_total (P : Plan) (x : I → ℝ) :
    ∑ a : Mask I, coeff P x a = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : I => Fin 4) (fun i a => weight P (x i) a)
  simpa only [weight_total,prod_const_one,coeff] using h.symm

/-- The complete sum over every mask, including the outcomes of all
one-bit tests. No independence between the coordinates of x is needed. -/
theorem mgf (P : Plan) (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    (∑ a : Mask I, exp (score P x a) * coeff P x a) ≤ 1 := by
  have he := Fintype.prod_sum (κ := fun _ : I => Fin 4)
    (fun i a => exp (increment P (x i) a) * weight P (x i) a)
  simp only [prod_mul_distrib,← Real.exp_sum,← score_exact] at he
  unfold coeff
  rw [← he]
  apply prod_le_one₀
  · intro i _
    exact sum_nonneg fun a _ =>
      mul_nonneg (Real.exp_pos _).le (weight_nonneg P (hx i) a)
  · exact fun i _ => increment_moment P (hx i)

variable {V : Type*} [Fintype V]

def cf (P : Plan) (x : V → I → ℝ) (μ : V → ℝ)
    (z : V × Mask I) := μ z.1 * coeff P (x z.1) z.2

/-- A mixture over an arbitrary correlated vector of potential bad fractions.
Only its total mass and support are used. -/
theorem mixed_mgf (P : Plan) (x : V → I → ℝ) (μ : V → ℝ)
    (hx : ∀ v i, x v i ∈ Set.Icc (0:ℝ) 1)
    (hμ : ∀ v, 0 ≤ μ v) (hm : (∑ v, μ v) ≤ 1) :
    (∑ z : V × Mask I, exp (score P (x z.1) z.2) * cf P x μ z) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  apply le_trans _ hm
  apply sum_le_sum
  intro v _
  simp only [cf]
  have h := mul_le_mul_of_nonneg_left (mgf P (x v) (hx v)) (hμ v)
  rw [mul_one,Finset.mul_sum] at h
  simpa only [mul_left_comm (μ v)] using h

/-- Weighted selection over mutually incompatible fixed-candidate laws.
There is no common random variable for all hypothetical data outcomes. -/
theorem winner {J : Type*} [Fintype J] {Z : J → Type*} [∀ j, Fintype (Z j)]
    (prior : J → ℝ) (u w a : ∀ j, Z j → ℝ)
    (hprior : ∀ j, 0 ≤ prior j) (hs : (∑ j, prior j) ≤ 1)
    (ha : ∀ j z, a j z ≤ w j z)
    (hm : ∀ j, (∑ z, exp (u j z) * w j z) ≤ 1) :
    (∑ j, ∑ z, prior j * exp (u j z) * a j z) ≤ 1 := by
  apply le_trans _ hs
  apply sum_le_sum
  intro j _
  have h : (∑ z, exp (u j z) * a j z) ≤ 1 := by
    apply le_trans _ (hm j)
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ha j z) (exp_pos _).le
  simpa only [Finset.mul_sum,mul_one,mul_assoc] using mul_le_mul_of_nonneg_left h (hprior j)

theorem winner_of_masks {J : Type*} [Fintype J] {W : J → Type*}
    [∀ j, Fintype (W j)] (prior : J → ℝ) (P : J → Plan)
    (x : ∀ j, W j → I → ℝ) (μ : ∀ j, W j → ℝ)
    (a : ∀ j, (W j × Mask I) → ℝ)
    (hprior : ∀ j, 0 ≤ prior j) (hs : (∑ j, prior j) ≤ 1)
    (hx : ∀ j v i, x j v i ∈ Set.Icc (0:ℝ) 1)
    (hμ : ∀ j v, 0 ≤ μ j v) (hm : ∀ j, (∑ v, μ j v) ≤ 1)
    (ha : ∀ j z, a j z ≤ cf (P j) (x j) (μ j) z) :
    (∑ j, ∑ z : W j × Mask I,
      prior j * exp (score (P j) (x j z.1) z.2) * a j z) ≤ 1 :=
  winner (Z := fun j => W j × Mask I) prior
    (fun j z => score (P j) (x j z.1) z.2)
    (fun j => cf (P j) (x j) (μ j)) a hprior hs ha
    (fun j => mixed_mgf (P j) (x j) (μ j) (hx j) (hμ j) (hm j))

end Masks
end UniversalDistillation
