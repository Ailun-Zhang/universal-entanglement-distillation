module

public import UniversalDistillation.MarkedTail

/-!
# Fixed two-state test families for the memory converse

The transition parameters can be chosen before taking N to infinity.
The exit probability is made small first. The entry probability is then
chosen to make the stationary phase entropy small. The marked-history
comparison is derived from the finite bridge laws.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Memory
open Finset Real Filter Online
open scoped Topology

open Budget

def phaseDensity (a b : ℝ) := a / (2*(a+b))

theorem choose_chain {β α R : ℝ} (ha : α < 1+β) (hr : R < 1) :
    ∃ a b : ℝ, Chain a b ∧ 0 < exponent α ((1-b)/2) β ∧
      R < 1-binaryEntropy (phaseDensity a b) := by
  let f := fun b : ℝ => exponent α ((1-b)/2) β
  have h2 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have h0 : 0 < f 0 := by
    unfold f exponent
    rw [sub_zero,one_div,Real.log_inv]
    field_simp
    linarith only [ha]
  have hc : ContinuousAt f 0 := by
    unfold f exponent
    fun_prop (disch := norm_num)
  have hgood : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ b < 1/2 ∧ 0 < f b := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds,
      (hc.eventually (eventually_gt_nhds h0)).filter_mono nhdsWithin_le_nhds]
      with b hb hu he
    exact ⟨hb,hu,he⟩
  obtain ⟨b,hb,hu,he⟩ := hgood.exists
  let g := fun a => 1-binaryEntropy (phaseDensity a b)
  have hg : ContinuousAt g 0 := by
    unfold g phaseDensity
    fun_prop (disch := positivity)
  have hg0 : R < g 0 := by simpa [g,binaryEntropy,phaseDensity] using hr
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1-b ∧ R < g a := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ)<1-b by linarith)).filter_mono nhdsWithin_le_nhds,
      (hg.eventually (eventually_gt_nhds hg0)).filter_mono nhdsWithin_le_nhds]
      with a h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨a,h1,h2,h3⟩ := hsmall.exists
  exact ⟨a,b,⟨h1,hb,hu.le,h2.le⟩,he,h3⟩

/-- A finite observable record with its two-sided hidden-state bridges.
The error bound is imposed on this single nominal process. -/
structure Trace (a b β R p : ℝ) (N L m q : ℕ) where
  n : ℕ
  w : Fin n → Marks (Fin m) → ℝ
  e : Fin n → Marks (Fin m) → ℝ
  Y : Fin n → Fin m → ℕ
  nonnegative : ∀ h z, 0 ≤ w h z
  errors : ∀ h z, 0 ≤ e h z
  normalized : (∑ h, weight w h) = 1
  bridge : ∀ h i (z : Marks (Fin m)), z i = false →
    Nonempty (Bridge L a b (w h z) (w h (flip i z)))
  markedRank : ∀ h (z : Marks (Fin m)) i, z i = true →
    Schmidt (2*q) (Y h i) (w h z-e h z) (e h z)
  allRank : ∀ h z i, Schmidt (L+2*q) (Y h i) (w h z-e h z) (e h z)
  risk : (∑ h, ∑ z, e h z) ≤ budget β N
  nominal : p = success w Y (N*R)

/-- Only rates below the phase hashing lower bound are tested, and
the transition probabilities do not vary with input length. -/
theorem two_state_lower {q : ℕ → ℕ} {β : ℝ} (hβ : 0 < β)
    (source : ∀ a b α R : ℝ, Chain a b → 0 < α → α < 1+β → 0 < R →
      R < 1-binaryEntropy (phaseDensity a b) →
      ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 1) ∧
      ∀ᶠ N in atTop, Nonempty
        (Trace a b β R (p N) N (width α N) (segments α N) (q N)))
    {t : ℝ} (ht : t < (1+β)/2) :
    ∀ᶠ N in atTop, t*logs N ≤ q N := by
  refine universal_lower hβ ?_ ht
  intro α R hα ha hR hr
  obtain ⟨a,b,H,hmargin,high⟩ := choose_chain ha hr
  obtain ⟨p,hp,htrace⟩ := source a b α R H hα ha hR high
  have hb := H.exitB
  have ha' := H.enter
  have h1 : 0 < 1-b := by linarith only [H.short]
  refine ⟨⟨(1-b)/2,a*b/(1-b),by positivity,by linarith,by positivity,
    hmargin,p,hp,?_⟩⟩
  filter_upwards [htrace] with N hn
  obtain ⟨T⟩ := hn
  refine ⟨⟨T.n,T.w,T.e,T.Y,T.nonnegative,T.errors,T.normalized,?_,
    T.markedRank,T.allRank,T.risk,T.nominal⟩⟩
  intro h
  exact (chain_marks H (T.bridge h)).odds (T.nonnegative h) (mark_positive H _).le

end Memory
end UniversalDistillation
