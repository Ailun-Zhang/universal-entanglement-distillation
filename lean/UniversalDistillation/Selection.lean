module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Exponential

/-!
# Stationary source supplement: finite menu selection and net yield

Each candidate may have an entirely different counterfactual label space.
All weights are joint, without conditioning on selection. Coordinates x can
be local training records paired with virtual labels on the retained data.
The rate statement uses only the training record as its common classical
variable. Each candidate retains its own data-error space.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace UniversalDistillation
open Finset

/-- Summing over the other training outcomes with a selection factor
in [0,1] cannot increase the original event probability. -/
theorem erase_selector {Y : Type*} (s : Finset Y) (mass pick : Y → ℝ)
    (hm : ∀ y ∈ s, 0 ≤ mass y)
    (hp : ∀ y ∈ s, 0 ≤ pick y ∧ pick y ≤ 1) :
    0 ≤ ∑ y ∈ s, pick y * mass y ∧
    (∑ y ∈ s, pick y * mass y) ≤ ∑ y ∈ s, mass y := by
  refine ⟨sum_nonneg ?_,sum_le_sum ?_⟩
  · exact fun y hy => mul_nonneg (hp y hy).1 (hm y hy)
  · exact fun y hy => mul_le_of_le_one_left (hm y hy) (hp y hy).2

variable {J : Type*} [Fintype J]
variable {X : J → Type*} [∀ j, Fintype (X j)]

def badMass (B : ∀ j, X j → Bool) (w : ∀ j, X j → ℝ) (j : J) : ℝ :=
  ∑ x, if B j x then w j x else 0

def pooled (a : ∀ j, X j → ℝ) : ℝ := ∑ j, ∑ x, a j x

theorem selector_union (B : ∀ j, X j → Bool) (w a : ∀ j, X j → ℝ)
    (β : J → ℝ) (ha : ∀ j x, a j x ≤ w j x)
    (ht : ∀ j, badMass B w j ≤ β j) :
    (∑ j, badMass B a j) ≤ ∑ j, β j := by
  apply sum_le_sum
  intro j _
  refine le_trans ?_ (ht j)
  unfold badMass
  apply sum_le_sum
  intro x _
  split
  · exact ha j x
  · exact le_rfl

/-- Good labels pay at most η times their actual selected mass. Bad labels
pay at most their own selected mass. The additive price for the hash is
therefore η, independent of the number of codes in the menu. -/
theorem selected_risk (B : ∀ j, X j → Bool) (w a e : ∀ j, X j → ℝ)
    (β : J → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (ha : ∀ j x, 0 ≤ a j x ∧ a j x ≤ w j x)
    (hpool : pooled a ≤ 1) (ht : ∀ j, badMass B w j ≤ β j)
    (he : ∀ j x, e j x ≤ a j x)
    (hgood : ∀ j x, B j x = false → e j x ≤ η*a j x) :
    pooled e ≤ (∑ j, β j) + η := by
  have h := selector_union B w a β (fun j x => (ha j x).2) ht
  have hr : pooled e ≤ (∑ j, badMass B a j) + η * pooled a := by
    unfold pooled badMass
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro x _
    cases hx : B j x with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte, zero_add] using hgood j x hx
    | true =>
      simp only [↓reduceIte]
      exact (he j x).trans (le_add_of_nonneg_right (mul_nonneg hη (ha j x).1))
  exact hr.trans (add_le_add h (mul_le_of_le_one_right hη hpool))

/-- Sufficient hypothesis for a common per-hypothesis tail bound.
The two events on the right need not be independent. -/
theorem tail_split {Z : Type*} [Fintype Z] (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z)
    (learn data estimate : Z → ℝ) (a : ℝ) :
    (∑ z, if estimate z + 3*a < data z then w z else 0) ≤
    (∑ z, if estimate z + a < learn z then w z else 0) +
    (∑ z, if learn z + 2*a < data z then w z else 0) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  split_ifs <;> linarith [hw z]

section Yield

variable {T : Type*} [Fintype T]

def below (μ : T → ℝ) (net : J → T → ℝ) (pick : T → J) (r : ℝ) : ℝ :=
  ∑ t, if net (pick t) t < r then μ t else 0

omit [Fintype J] in
/-- A *fixed* comparison candidate is enough for a lower tail of the
chosen net yield. The expected training error is taken before selection. -/
theorem lower_tail (μ : T → ℝ) (net : J → T → ℝ) (pick : T → J)
    (j₀ : J) (estimate : T → ℝ) (r ε : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hμ : ∀ t, 0 ≤ μ t) (hx : ∀ t, 0 ≤ estimate t)
    (hsel : ∀ t, net j₀ t ≤ net (pick t) t)
    (hnet : ∀ t, estimate t ≤ θ → r ≤ net j₀ t)
    (hmean : (∑ t, μ t * estimate t) ≤ ε) :
    below μ net pick r ≤ ε/θ := by
  rw [le_div_iff₀ hθ, below, Finset.sum_mul]
  apply le_trans _ hmean
  apply sum_le_sum
  intro t _
  split
  · rename_i hd
    have h : θ < estimate t := by
      by_contra! hh
      exact (not_lt_of_ge ((hnet t hh).trans (hsel t))) hd
    exact mul_le_mul_of_nonneg_left h.le (hμ t)
  · rw [zero_mul]
    exact mul_nonneg (hμ t) (hx t)

/-- A net score is raw payload minus *all* check symbols, clipped at zero.
The theorem uses realized net scores and no pointwise upper bound on the
number of unreliable tiles conditional on a favorable outcome. -/
def netScore (raw checks : J → T → ℝ) (j : J) (t : T) :=
  max 0 (raw j t - checks j t)

omit [Fintype J] [Fintype T] in
theorem net_from_penalty {raw checks : J → T → ℝ}
    (j₀ : J) (estimate : T → ℝ) {r θ : ℝ}
    (h : ∀ t, estimate t ≤ θ → checks j₀ t + r ≤ raw j₀ t) :
    ∀ t, estimate t ≤ θ → r ≤ netScore raw checks j₀ t := by
  intro t ht
  exact le_trans (by linarith only [h t ht] : r ≤ raw j₀ t - checks j₀ t) (le_max_right _ _)

/-- The tail of the weighted *correct* yield after paying both the learning
risk and the hash risk. The two data hypotheses are explicit: e is the
actual error mass, and distilling fewer than r or failing the projection
test covers the complement of G. -/
theorem net_success (B : ∀ j, X j → Bool) (w a e : ∀ j, X j → ℝ)
    (β : J → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (ha : ∀ j x, 0 ≤ a j x ∧ a j x ≤ w j x)
    (hpool : pooled a ≤ 1) (ht : ∀ j, badMass B w j ≤ β j)
    (he : ∀ j x, e j x ≤ a j x)
    (hgood : ∀ j x, B j x = false → e j x ≤ η*a j x)
    (μ : T → ℝ) (raw checks : J → T → ℝ) (pick : T → J)
    (j₀ : J) (estimate : T → ℝ) (r ε G : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hμ : ∀ t, 0 ≤ μ t) (hx : ∀ t, 0 ≤ estimate t)
    (hsel : ∀ t, netScore raw checks j₀ t ≤ netScore raw checks (pick t) t)
    (hnet : ∀ t, estimate t ≤ θ → checks j₀ t + r ≤ raw j₀ t)
    (hmean : (∑ t, μ t * estimate t) ≤ ε)
    (hcover : 1 - G ≤ below μ (netScore raw checks) pick r + pooled e) :
    1 - ε/θ - (∑ j, β j) - η ≤ G := by
  have h₁ := selected_risk B w a e β hη ha hpool ht he hgood
  have h₂ := lower_tail μ (netScore raw checks) pick j₀ estimate r ε hθ hμ hx
    hsel (net_from_penalty j₀ estimate hnet) hmean
  linarith only [h₁,h₂,hcover]

end Yield

end UniversalDistillation
