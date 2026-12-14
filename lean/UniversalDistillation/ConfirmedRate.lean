module

public import UniversalDistillation.ConfirmedTail
public import UniversalDistillation.TwoStateLower

/-!
# The incoming-memory coefficient for confirmed delivery

Assume the rate threshold has probability at least p > 0 at every
sufficiently large length on a single fixed hidden-state process. A
vanishing failure budget and the segment hazard then force a one-wire
lower bound even without convergence of the full yield distribution.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Confirmed
open Finset Real Filter Online
open scoped Topology

open Memory Budget

variable {a b : ℝ}

theorem mark_le_one (H : Chain a b) (l : ℕ) : markRate a b l ≤ 1 := by
  have hb := H.exitB
  have hu := H.short
  have hp : 0 < 1-b := by linarith
  have he : a*b/(1-b) ≤ b := (div_le_iff₀ hp).mpr (by
    linarith only [mul_le_mul_of_nonneg_right H.rare hb.le])
  exact (mul_le_of_le_one_right
    (div_nonneg (mul_nonneg H.enter.le hb.le) hp.le)
    (pow_le_one₀ (n := l) (by positivity) (by linarith : (1-b)/2 ≤ 1))).trans
      (he.trans (by linarith))

/-- The pre-release mark comparison comes from nonnegative likelihoods
of the currently visible record and all earlier virtual tests. -/
structure Marked (P : Process) (l : ℕ) (a b : ℝ) where
  part : ℕ → Fin P.cells → ℝ
  loss : ℕ → Fin P.cells → ℝ
  bridge : ∀ t, t < P.steps → ∀ i,
    Nonempty (Bridge l a b (P.slice t i t - part t i) (part t i))
  positive : ∀ t, t < P.steps → ∀ i, 0 ≤ loss t i
  included : ∀ t, t < P.steps → ∀ i, loss t i ≤ P.hazard t i
  separate : ∀ t, t < P.steps → ∀ i, Schmidt (P.incoming t i) (P.issued t i)
    (part t i - loss t i) (loss t i)
  general : ∀ t, t < P.steps → ∀ i, Schmidt (P.incoming t i+l) (P.issued t i)
    (P.slice t i (t+1)) (P.hazard t i)

def Marked.cut {P : Process} {l : ℕ} (M : Marked P l a b) (H : Chain a b) :
    Cut P l (markRate a b l) where
  marked := M.part
  loss := M.loss
  posterior t ht i := by
    obtain ⟨B⟩ := M.bridge t ht i
    simpa only [sub_add_cancel] using Memory.posterior H B
  loss_nonneg := M.positive
  loss_le := M.included
  markedRank := M.separate
  allRank := M.general

private theorem normalized {P : Process} {l N q : ℕ} {ζ β p R : ℝ}
    (hN : 0 < N) (hζ : 0 < ζ) (h1 : ζ ≤ 1)
    (C : Cut P l ζ) (hp : 0 < p) (hsmall : budget β N ≤ p/4)
    (hrisk : P.risk ≤ budget β N) (hs : p ≤ P.tail (N*R))
    (hcap : ∀ t, t < P.steps → ∀ i, P.incoming t i ≤ q) :
    R-(4/p)*((l:ℝ)/((N:ℝ)^(β+1)*ζ)) ≤ P.steps*(q:ℝ)/N := by
  let t := (N:ℝ)*R - P.steps*q
  have hb : 0 ≤ budget β N := P.risk_nonnegative.trans hrisk
  have he : p/2 ≤ P.tail (N*R) - 2*P.risk := by linarith
  have ht : t*(p/2) ≤ l*(2/ζ)*budget β N := by
    have h := confirmed_tail C hζ h1 (t := N*R) (fixed_wires P hcap)
    have h2 : (2-ζ)/ζ ≤ 2/ζ := div_le_div_of_nonneg_right (by linarith) hζ.le
    refine le_trans (mul_le_mul (le_max_right _ _) he (by positivity) (le_max_left _ _)) ?_
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hrisk
      P.risk_nonnegative (by positivity))
  have hn := Nat.cast_pos (α := ℝ) |>.mpr hN
  have hx := Real.rpow_pos_of_pos hn β
  rw [Real.rpow_add hn,Real.rpow_one]
  unfold t budget at ht
  field_simp at ht ⊢
  linarith only [ht]

/-- Each N has its own finite protocol and partition. The comparison
does not require a positive success bound at every earlier N. -/
def Trials (q : ℕ → ℕ) (β α R a b p : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∃ P : Process, P.steps = segments α N ∧
    Nonempty (Marked P (width α N) a b) ∧
    (∀ t, t < P.steps → ∀ i, P.incoming t i ≤ q N) ∧
    P.risk ≤ budget β N ∧ p ≤ P.tail (N*R)

theorem one_wire {q : ℕ → ℕ} {β α R p : ℝ}
    (H : Chain a b) (hβ : 0 < β) (hα : 0 < α) (hp : 0 < p)
    (margin : 0 < Memory.exponent α ((1-b)/2) β)
    (h : Trials q β α R a b p) {t : ℝ} (ht : t < α*R) :
    ∀ᶠ N in atTop, t*logs N ≤ q N := by
  let r := fun N => markRate a b (width α N)
  have hb := H.exitB
  have ha := H.enter
  have hu : 0 < 1-b := by linarith only [H.short]
  have hv := marks_vanish hα (by positivity : 0 < (1-b)/2) (by linarith)
    (by positivity : 0 < a*b/(1-b)) margin r (Eventually.of_forall fun _ => le_rfl)
  have hf := (tendsto_const_nhds (x := R) (f := atTop)).sub (hv.const_mul (4/p))
  rw [mul_zero,sub_zero] at hf
  have hg := ((cover_limit hα).div (width_limit hα) hα.ne').const_mul t
  have ht' : t*(1/α) < R := by field_simp; linarith only [ht]
  have he := hg.eventually_lt hf ht'
  have hs := (budget_zero hβ).eventually (eventually_lt_nhds (show 0 < p/4 by positivity))
  filter_upwards [he,hs,h,width_large hα,eventually_gt_atTop (0:ℕ),
    logs_grow.eventually (eventually_gt_atTop 0)] with N hlt hs' hN hw hn hl
  obtain ⟨P,hm,⟨M⟩,hc,hr,hy⟩ := hN
  have h0 := normalized hn (mark_positive H _) (mark_le_one H _)
    (M.cut H) hp hs'.le hr hy hc
  rw [hm] at h0
  have hh : t*(cover α N / ((width α N:ℝ)/logs N)) <
      (segments α N:ℝ)*q N/N := lt_of_lt_of_le hlt h0
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hw' := Nat.cast_pos (α := ℝ) |>.mpr hw
  have hm' : 0 < (segments α N:ℝ) := by
    have hle : (N:ℝ)/width α N ≤ (segments α N:ℝ) := Nat.le_ceil _
    exact lt_of_lt_of_le (by positivity) hle
  unfold cover at hh
  field_simp at hh
  linarith only [hh]

/-- For every t < 1+β, each common bound on coherent storage for
confirmed delivery eventually dominates t log₂ N. The challenge family
uses the fixed two-state sources of the entropy test. -/
theorem universal_lower {q : ℕ → ℕ} {β : ℝ} (hβ : 0 < β)
    (source : ∀ a b α R : ℝ, Chain a b → 0 < α → α < 1+β → 0 < R →
      R < 1-binaryEntropy (phaseDensity a b) → ∃ p, 0 < p ∧ Trials q β α R a b p)
    {t : ℝ} (ht : t < 1+β) : ∀ᶠ N in atTop, t*logs N ≤ q N := by
  by_cases h : t ≤ 0
  · filter_upwards [logs_grow.eventually (eventually_ge_atTop 0)] with N hN
    exact (mul_nonpos_of_nonpos_of_nonneg h hN).trans (Nat.cast_nonneg _)
  let α := ((1+β)+t)/2
  have ha : 0 < α := by unfold α; linarith
  have ha' : α < 1+β := by unfold α; linarith
  have ha'' : t < α := by unfold α; linarith
  let R := (1+t/α)/2
  have hR : 0 < R := by
    have ht' := lt_of_not_ge h
    unfold R
    positivity
  have hR' : R < 1 := by
    unfold R
    have hh := (div_lt_one ha).mpr ha''
    linarith
  obtain ⟨a,b,H,hmargin,high⟩ := choose_chain ha' hR'
  obtain ⟨p,hp,Q⟩ := source a b α R H ha ha' hR high
  apply one_wire H hβ ha hp hmargin Q
  unfold R
  field_simp
  linarith only [ha'']

end Confirmed
end UniversalDistillation
