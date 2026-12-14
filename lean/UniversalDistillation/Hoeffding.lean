module

public import UniversalDistillation.Online
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hoeffding's lemma on a finite alphabet

The proof integrates the log-partition curvature bound twice by
monotonicity. This is the conditional moment estimate used for online calibration.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace UniversalDistillation
namespace Online
open Finset Real Set

variable {J : Type*} [Fintype J]

/-- Unnormalized moments of the exponentially tilted weights. -/
def moment (p x : J → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j, p j * x j ^ k * exp (t*x j)

theorem moment_derivative (p x : J → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (moment p x k) (moment p x (k+1) t) t := by
  unfold moment
  apply HasDerivAt.fun_sum
  intro j _
  have h := (((hasDerivAt_id' t).mul_const (x j)).exp).const_mul (p j * x j^k)
  convert h using 1
  ring

theorem moment_positive {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hn : ∑ j, p j = 1) (x : J → ℝ) (t : ℝ) : 0 < moment p x 0 t := by
  have hx : 0 < ∑ j, p j := by rw [hn]; norm_num
  obtain ⟨i,hi,hpos⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => hp j)).mp hx
  apply Finset.sum_pos'
  · intro j _
    simp only [pow_zero,mul_one]
    exact mul_nonneg (hp j) (exp_pos _).le
  · exact ⟨i,hi, by simpa only [pow_zero,mul_one] using mul_pos hpos (exp_pos (t*x i))⟩

theorem moment_second {p x : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    {A : ℝ} (hx : ∀ j, |x j| ≤ A) (t : ℝ) :
    moment p x 2 t ≤ A^2 * moment p x 0 t := by
  unfold moment
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  rw [sq_abs] at hh
  have he := mul_le_mul_of_nonneg_right hh (mul_nonneg (hp i) (exp_pos (t*x i)).le)
  simp only [pow_zero,mul_one]
  linarith only [he]

def slopeExcess (p x : J → ℝ) (A t : ℝ) : ℝ :=
  (∑ j, p j * x j) + A^2*t - moment p x 1 t / moment p x 0 t

theorem slope_monotone {p x : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hn : ∑ j, p j = 1) {A : ℝ} (hx : ∀ j, |x j| ≤ A) :
    Monotone (slopeExcess p x A) := by
  let Z := moment p x 0
  let Z' := moment p x 1
  let Z'' := moment p x 2
  let d := fun t => A^2 - (Z'' t*Z t - Z' t*Z' t) / Z t^2
  have hz : ∀ t, 0 < Z t := moment_positive hp hn x
  have hd : ∀ t, HasDerivAt (slopeExcess p x A) (d t) t := by
    intro t
    have h₁ := ((hasDerivAt_id' t).const_mul (A^2)).const_add (∑ j, p j*x j)
    have h₂ := (moment_derivative p x 1 t).fun_div (moment_derivative p x 0 t) (hz t).ne'
    have h := h₁.fun_sub h₂
    convert h using 1
    · rfl
    simp only [mul_one,d,Z,Z',Z'']
  apply monotone_of_hasDerivAt_nonneg hd
  intro t
  change 0 ≤ A^2 - (Z'' t*Z t - Z' t*Z' t)/Z t^2
  rw [sub_nonneg,div_le_iff₀ (pow_pos (hz t) 2)]
  have h : Z'' t ≤ A^2 * Z t := moment_second hp hx t
  nlinarith only [mul_le_mul_of_nonneg_right h (hz t).le,sq_nonneg (Z' t)]

theorem finite_hoeffding {p x : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hn : ∑ j, p j = 1) {A : ℝ} (hx : ∀ j, |x j| ≤ A)
    {l : ℝ} (hl : 0 ≤ l) :
    log (∑ j, p j * exp (l*x j)) ≤ l * (∑ j, p j * x j) + l^2*A^2/2 := by
  let g := fun t => t * (∑ j, p j * x j) + t^2*A^2/2 - log (moment p x 0 t)
  have hd : ∀ t, HasDerivAt g (slopeExcess p x A t) t := by
    intro t
    have h₁ := (hasDerivAt_id' t).mul_const (∑ j, p j*x j)
    have h₂ := (((hasDerivAt_id' t).fun_pow 2).mul_const (A^2)).div_const 2
    have h₃ := (moment_derivative p x 0 t).log (moment_positive hp hn x t).ne'
    have h := (h₁.fun_add h₂).fun_sub h₃
    convert h using 1
    unfold slopeExcess
    push_cast
    norm_num
    ring
  have h0 : slopeExcess p x A 0 = 0 := by simp [slopeExcess,moment,hn]
  have hM : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv,← h0]
      exact slope_monotone hp hn hx (interior_subset ht)
  have h := hM (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) hl hl
  simpa [g,moment,hn,sub_nonneg] using h

/-- Conditional moment bound in unnormalized form. The mass may be zero. -/
theorem centered_moment {p x : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (h0 : ∑ j, p j * x j = 0) {A : ℝ} (hx : ∀ j, |x j| ≤ A)
    {l : ℝ} (hl : 0 ≤ l) :
    (∑ j, p j * exp (l*x j)) ≤ (∑ j, p j) * exp (l^2*A^2/2) := by
  let mass := ∑ j, p j
  have hmass : 0 ≤ mass := sum_nonneg (fun j _ => hp j)
  rcases hmass.eq_or_lt with hz | hpos
  · have hp0 (j : J) : p j = 0 := by
      have h : p j ≤ mass := single_le_sum (f := p) (fun i _ => hp i) (mem_univ j)
      exact le_antisymm (h.trans hz.ge) (hp j)
    simp [hp0]
  let r := fun j => p j / mass
  have hr (j : J) : 0 ≤ r j := div_nonneg (hp j) hpos.le
  have hn : ∑ j, r j = 1 := by
    unfold r
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hpos.ne'
  have scale (a : J → ℝ) : (∑ j, r j * a j) = (∑ j, p j * a j) / mass := by
    simp only [r, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
  have h := finite_hoeffding hr hn hx hl
  have hs : 0 < ∑ j, r j * exp (l*x j) := by
    simpa [moment] using moment_positive hr hn x l
  rw [scale x,h0,zero_div,mul_zero,zero_add] at h
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log hs,scale (fun j => exp (l*x j))] at he
  rw [mul_comm (∑ j, p j)]
  exact (div_le_iff₀ hpos).mp he

end Online
end UniversalDistillation
