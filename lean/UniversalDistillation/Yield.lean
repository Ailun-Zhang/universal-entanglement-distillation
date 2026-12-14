module

public import UniversalDistillation.Selection
public import UniversalDistillation.Split

/-!
The last step for Theorem U: compare each fixed candidate under its own
counterfactual measure, then average over the actual training menu.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Real Finset
namespace UniversalDistillation

variable {J T : Type*} [Fintype J] [Fintype T]
variable {X : J → Type*} [∀ j, Fintype (X j)]

/-- The counterfactual exponential moment is taken before the winner
is chosen. A deterministic threshold pays one unit of exponential tail. -/
theorem exponential_tail {Z : Type*} [Fintype Z] (w S : Z → ℝ)
    (B : Z → Bool) (u : ℝ) (hw : ∀ z, 0 ≤ w z)
    (hB : ∀ z, B z = true → u ≤ S z)
    (hm : (∑ z, exp (S z) * w z) ≤ 1) :
    (∑ z, if B z then w z else 0) ≤ exp (-u) := by
  rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos _),Finset.mul_sum]
  apply le_trans _ hm
  refine sum_le_sum ?_
  intro z _
  cases hz : B z with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (hw z)
  | true =>
    simp only [↓reduceIte]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hB z hz)) (hw z)

def weighted (μgood : T → ℝ) (net : J → T → ℝ) (pick : T → J) (r : ℝ) :=
  ∑ t, if net (pick t) t < r then 0 else μgood t

omit [Fintype J] in
theorem cover (μ G : T → ℝ) (net : J → T → ℝ) (pick : T → J) (r : ℝ)
    (hm : ∑ t, μ t = 1) (hdom : ∀ t, G t ≤ μ t) :
    1-weighted G net pick r ≤ below μ net pick r + ∑ t, (μ t - G t) := by
  unfold weighted below
  rw [← hm,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  split <;> linarith only [hdom t]

/-- An integrated lower bound on successful net payload. The same training
measure μ is used for the score decision and the overlap weights G. The
physical error identity is stated as a mass inequality, allowing abort. -/
theorem delivered_net (w a e S : ∀ j, X j → ℝ) (B : ∀ j, X j → Bool)
    (u : J → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (ha : ∀ j x, 0 ≤ a j x ∧ a j x ≤ w j x)
    (hpool : pooled a ≤ 1)
    (hB : ∀ j x, B j x = true → u j ≤ S j x)
    (hmgf : ∀ j, (∑ x, exp (S j x)*w j x) ≤ 1)
    (he : ∀ j x, e j x ≤ a j x)
    (hgood : ∀ j x, B j x = false → e j x ≤ η*a j x)
    (μ G : T → ℝ) (raw checks : J → T → ℝ) (pick : T → J)
    (j₀ : J) (estimate : T → ℝ) (r ε : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hμ : ∀ t, 0 ≤ μ t) (hx : ∀ t, 0 ≤ estimate t)
    (hsel : ∀ t, netScore raw checks j₀ t ≤ netScore raw checks (pick t) t)
    (hnet : ∀ t, estimate t ≤ θ → checks j₀ t + r ≤ raw j₀ t)
    (hmean : (∑ t, μ t * estimate t) ≤ ε)
    (hm : ∑ t, μ t = 1) (hdom : ∀ t, G t ≤ μ t)
    (herrors : (∑ t, (μ t - G t)) ≤ pooled e) :
    1 - ε/θ - (∑ j, exp (-(u j))) - η ≤ weighted G (netScore raw checks) pick r := by
  have ht : ∀ j, badMass B w j ≤ exp (-(u j)) := by
    intro j
    exact exponential_tail _ _ _ _ (fun x => (ha j x).1.trans (ha j x).2) (hB j) (hmgf j)
  apply net_success B w a e (fun j => exp (-(u j))) hη ha hpool ht he hgood
    μ raw checks pick j₀ estimate r ε _ hθ hμ hx hsel hnet hmean
  exact (cover μ G _ _ _ hm hdom).trans (add_le_add le_rfl herrors)

end UniversalDistillation
