module

public import UniversalDistillation.FlatTradeoff

/-!
# Confirmed delivery with sublinear spectral loss

A common O(log N) coherent reserve forces a strict rate loss at every
positive reliability exponent. The claims here require the single-cut
comparison in Ledger. They also allow a nonflat spectrum with a vanishing
aggregate cost per site.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Confirmed
open Finset Real Filter Online
open scoped Topology

open Memory

/-- Each fixed segment scale tests the same memory function. The
probability lower bound and defect allowance may depend on the scale. -/
def Feasible (w : ℕ → ℝ) (β R : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ (p : ℝ) (δ : ℕ → ℝ), 0 < p ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, Nonempty (Test α β R (w N) p (δ N) N)

variable {β R C : ℝ} {w : ℕ → ℝ}

private theorem test_scale (hβ : 0 < β) (ok : Feasible w β R)
    (hw : ∃ᶠ N in atTop, w N ≤ C*logs N) {α : ℝ} (ha : 0 < α) :
    R ≤ envelope α β C := by
  obtain ⟨p,δ,hp,hδ,hT⟩ := ok α ha
  exact rate_ceiling ha hβ hp hδ w (hw.and_eventually hT)

theorem bounded_rate_gap (hβ : 0 < β) (hC : 0 ≤ C)
    (hw : ∃ᶠ N in atTop, w N ≤ C*logs N) (ok : Feasible w β R) :
    R < 1 := by
  have h := test_scale hβ ok hw (show 0 < C+1 by positivity)
  refine lt_of_le_of_lt h ?_
  rw [envelope,div_lt_one (by positivity)]
  linarith only [hβ]

/-- Optimizing the segment scale gives C ≥ βR²/[4(1-R)]. -/
theorem coefficient_lower (hβ : 0 < β) (hC : 0 ≤ C) (hr : 0 < R)
    (hw : ∃ᶠ N in atTop, w N ≤ C*logs N) (ok : Feasible w β R) :
    β*R^2/(4*(1-R)) ≤ C := by
  have h1 := bounded_rate_gap hβ hC hw ok
  have hr' := sub_pos.mpr h1
  let a := β*R/(2*(1-R))
  have ha : 0 < a := by unfold a; positivity
  have h := test_scale hβ ok hw ha
  rw [envelope,le_div_iff₀ (by positivity)] at h
  have h₁ : 2*a*(1-R) = β*R := by unfold a; field_simp
  have h₂ : a*R ≤ 2*C := by
    apply (mul_le_mul_iff_right₀ hβ).mp
    linarith only [h,congrArg (fun z : ℝ => a*z) h₁]
  rw [div_le_iff₀ (by positivity)]
  linarith only [congrArg (fun z : ℝ => R*z) h₁,
    mul_le_mul_of_nonneg_right h₂ hr'.le]

/-- Equivalent closed form for C>0. -/
theorem optimized_ceiling (hβ : 0 < β) (hC : 0 < C) (hr : 0 < R)
    (hw : ∃ᶠ N in atTop, w N ≤ C*logs N) (ok : Feasible w β R) :
    R ≤ 2/(1+√(1+β/C)) := by
  have h1 := bounded_rate_gap hβ hC.le hw ok
  have h := coefficient_lower hβ hC.le hr hw ok
  rw [div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr h1))] at h
  have hsq : 1+β/C ≤ ((2-R)/R)^2 := by
    field_simp
    linarith only [h]
  have ht := (Real.sqrt_le_iff).mpr
    ⟨show 0 ≤ (2-R)/R from div_nonneg (by linarith) hr.le,hsq⟩
  rw [le_div_iff₀ hr] at ht
  rw [le_div_iff₀ (by positivity)]
  linarith only [ht]

/-- Every rate strictly below one on a common memory budget forces
w/log₂ N to diverge. No prescribed speed of divergence is used. -/
theorem superlog (hβ : 0 < β)
    (hall : ∀ R : ℝ, 0 < R → R < 1 → Feasible w β R) :
    Tendsto (fun N => w N/logs N) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  let C := max 0 b
  have hc : 0 ≤ C := le_max_left _ _
  have hg : envelope (C+1) β C < 1 := by
    rw [envelope,div_lt_one (by positivity)]
    linarith only [hβ]
  have hn : 0 ≤ envelope (C+1) β C := by unfold envelope; positivity
  let R := (1+envelope (C+1) β C)/2
  have hr : 0 < R := by unfold R; positivity
  have h1 : R < 1 := by unfold R; linarith
  have h : ∀ᶠ N in atTop, C*logs N < w N := by
    by_contra he
    have hw : ∃ᶠ N in atTop, w N ≤ C*logs N := by
      intro hf
      exact he (hf.mono fun _ h' => lt_of_not_ge h')
    have ht := test_scale hβ (hall R hr h1) hw (show 0 < C+1 by positivity)
    unfold R at ht
    linarith
  filter_upwards [h,logs_grow.eventually (eventually_gt_atTop 0)] with N hw hl
  exact (show b ≤ C from le_max_right _ _).trans ((le_div_iff₀ hl).mpr hw.le)

end Confirmed
end UniversalDistillation
