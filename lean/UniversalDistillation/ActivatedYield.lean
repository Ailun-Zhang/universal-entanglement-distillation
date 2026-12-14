module

public import UniversalDistillation.ComparisonLimit

/-!
# Rate delivery under permanent activation

The direct arm may depend strongly on the source. The controller
needs no bound on the probability of switching. No lower yield estimate
is required of any of the additional fast arms.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Packet Delivery Memory
variable {S : Type*} {M : Delivery.Task S} (A : Growth) (P : Packet.Library M)
  {β : ℝ} {x : S} {T : ∀ N, Run (design A P N)} (Q : ∀ N, Switch (T N))

/-- Only general arms supply comparison witnesses. The cell bounds u
include *every* history. Their nonnegativity is what permits deleting
the disabled histories before taking the unconditional average. -/
def Windows (β : ℝ) (x : S) : Prop :=
  ∀ᶠ N in atTop, ∀ j (hj : admitted P N j), ∀ t, t < (design A P N).m →
    ∃ (F : Batches ((P.menu j).tiles (A.frame N)) (P.menu j).pairs
      (A.packet N) (depth (A.packet N))) (u : Fin (T N).n → ℝ),
      Partitioned F ∧ F.marginals ((P.menu j).error x) ∧
      (∀ g, (F.group g).b*(P.menu j).pairs ≤ groupCap N) ∧
      (∀ i, 0 ≤ u i) ∧
      (∀ i, (Q N).active t i = true → (T N).gap t i (slot A P hj) ≤ u i) ∧
      (∑ i, u i) ≤ F.shortfall (A.menuQ β N)/A.frame N

def lower (R : ℝ) (N : ℕ) := (Q N).short N R

theorem delivered (hβ : 0 < β) (hM : M.capacity x ≤ 1) (hc : Covers P.menu)
    (hgoal : ∀ N, (Q N).target = A.directGoal β N)
    (hw : Windows A P Q β x)
    {R : ℝ} (hR : 0 ≤ R) (hr : (R:EReal) < M.capacity x) :
    Tendsto (lower A P Q R) atTop (𝓝 0) := by
  obtain ⟨r,hf,hgt⟩ := M.below_capacity hr
  have hr1 : r ≤ 1 := by
    rw [← EReal.coe_le_coe_iff,EReal.coe_one]
    have hh : (r:EReal) ≤ M.capacity x := le_iSup_of_le r (le_iSup_of_le hf le_rfl)
    exact hh.trans hM
  let d := (r-R)/4
  have hd : 0 < d := by unfold d; linarith
  have hd' : R+2*d < r := by unfold d; linarith
  rw [tendsto_order]
  constructor
  · intro b hb
    refine Eventually.of_forall ?_
    intro N
    refine hb.trans_le ?_
    unfold lower Switch.short
    apply sum_nonneg
    intro w _
    split
    · exact (T N).nonneg w
    · exact le_rfl
  intro ε hε
  obtain ⟨j,hj,hgross,hs⟩ := witness P hc hf (by positivity) hd'
    (show 0 < ε*d/2 by positivity)
  let E := P.menu j
  let gap := fun N => (↑(E.tiles (A.frame N)):ℝ)/A.frame N *
    (1+2*E.pairs*E.error x) + A.cost β N E.pairs
  have hg : Tendsto gap atTop (𝓝 (markerCost E x)) := by
    have h := ((E.shares A.schedule).mul_const (1+2*E.pairs*E.error x)).add
      (A.cost_zero hβ E.pairs)
    rw [add_zero] at h
    exact h
  have hq := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp A.schedule.m_grow).add
    (hg.div_const d)
  rw [zero_add] at hq
  have h1 := hq.eventually (eventually_lt_nhds
    (show markerCost E x/d < ε by rw [div_lt_iff₀ hd]; linarith only [hs,mul_pos hε hd]))
  have hlim := (benchmark_limit A P j d).sub (switch_cost_limit A P Q hβ hgoal)
  rw [sub_zero] at hlim
  have h2 := hlim.eventually
    (eventually_gt_nhds (show R < (P.menu j).gross-d by linarith only [hj,hd]))
  filter_upwards [h1,h2,admitted_eventually P j,A.available hβ,hw,eventually_gt_atTop (0:ℕ)]
    with N hn hv ha hz ht hN
  change R < benchmark A P j N d-(Q N).toll N at hv
  rw [benchmark,← cap_eq A P ha] at hv
  refine lt_of_le_of_lt ((Q N).comparator (slot A P ha)
    (cap_le_one A P ha (hgross.trans hr1)) hN hd (δ := gap N) ?_ hv.le) hn
  intro t htime
  obtain ⟨F,u,hf',hm,_,hu,henabled,hcap⟩ := ht j ha t htime
  refine ((Q N).omit_disabled (slot A P ha) t u hu henabled).trans (hcap.trans ?_)
  exact site_charge F hf' hβ hz (Nat.div_le_self _ _) hm

end Controller
end UniversalDistillation
