module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! A Bernoulli test/keep split. Only the single-site scalar comparison
and its product are proved. No independent quantum input law is assumed.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace UniversalDistillation
open Real Finset

def exponent (p q θ : ℝ) := log (1 + p*(1-exp (-θ))/(2*q))

def factor (p q θ l x y : ℝ) :=
  p * (1 - (1-exp (-θ))*y) + q*(1+(exp l-1)*x) + (1-p-q)

theorem bernoulli_factor {p q θ : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (ht : 0 ≤ θ) (x : ℝ) :
    factor p q θ (exponent p q θ) x (x/2) = 1 := by
  have h : 0 ≤ 1-exp (-θ) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  unfold factor exponent
  rw [Real.exp_log (by positivity)]
  field_simp
  ring

theorem monotone_factor {p q θ x y : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (ht : 0 ≤ θ) (hy : x/2 ≤ y) :
    factor p q θ (exponent p q θ) x y ≤ 1 := by
  have h : 0 ≤ 1-exp (-θ) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have he := bernoulli_factor hp hq ht x
  unfold factor at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hy (mul_nonneg hp h)]

theorem secant {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (l : ℝ) :
    exp (l*x) ≤ 1+(exp l-1)*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ l)
    (sub_nonneg.mpr hx1) hx (show 1-x+x=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
  rw [mul_comm l]
  linarith only [h]

def boundedFactor (p q θ x y : ℝ) :=
  p * (1-(1-exp (-θ))*y) + q*exp (exponent p q θ*x) + (1-p-q)

theorem bounded_factor_le {p q θ x y : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (ht : 0 ≤ θ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : x/2 ≤ y) :
    boundedFactor p q θ x y ≤ 1 := by
  apply le_trans _ (monotone_factor hp hq ht hy)
  unfold boundedFactor factor
  linarith only [mul_le_mul_of_nonneg_left (secant hx hx1 (exponent p q θ)) hq.le]

theorem product_bound {I : Type*} (s : Finset I) (x y : I → ℝ)
    {p q θ : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hpq : p+q ≤ 1) (ht : 0 ≤ θ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i ∈ s, x i/2 ≤ y i ∧ y i ≤ 1) :
    (∏ i ∈ s, boundedFactor p q θ (x i) (y i)) ≤ 1 := by
  refine Finset.prod_le_one₀ ?_ ?_
  · intro i hi
    have hpos : 0 ≤ 1-exp (-θ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    have h1 : (1-exp (-θ))*y i ≤ 1 :=
      (mul_le_of_le_one_right hpos (hy i hi).2).trans
        (sub_le_self _ (Real.exp_pos _).le)
    exact add_nonneg
      (add_nonneg (mul_nonneg hp (sub_nonneg.mpr h1)) (mul_nonneg hq.le (Real.exp_pos _).le))
      (by linarith only [hpq] : 0 ≤ 1-p-q)
  · intro i hi
    exact bounded_factor_le hp hq ht (hx i hi).1 (hx i hi).2 (hy i hi).1

end UniversalDistillation
