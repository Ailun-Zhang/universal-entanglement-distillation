module

public import UniversalDistillation.PacketCost

/-!
# A growing menu with explicit per-frame storage restrictions

A code is admitted once the slot count also covers its length,
output size and declared implementation size. Each of these numbers
is fixed for one expert. The proof accounts for the one-bit tile marker
by taking a sufficiently long fixed code before growing the input.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Packet
open Finset Real Filter Online
open scoped Topology

open Delivery Memory
variable {S : Type*} {M : Delivery.Task S}

/-- An arbitrary fixed finite implementation cost can be used for each
candidate. This allows a common enumeration of finite circuit trees. -/
structure Library (M : Delivery.Task S) where
  menu : ℕ → Expert M
  footprint : ℕ → ℕ

variable (P : Library M)

def Library.ready (N j : ℕ) : Prop :=
  (P.menu j).width ≤ slots N ∧ (P.menu j).pairs ≤ slots N ∧ P.footprint j ≤ slots N

instance (N j : ℕ) : Decidable (P.ready N j) := by unfold Library.ready; infer_instance

def Library.design (N : ℕ) : Design where
  m := schedule.m N
  B := length N
  J := slots N
  γ := explore (schedule.m N)
  u := scale (schedule.m N)
  cap j := if P.ready N j.val then
    (P.menu j.val).tiles (length N)*(P.menu j.val).pairs else 0
  frames := schedule.m_pos N
  sites := schedule.positive N
  arms := le_max_left 1 _
  explore := (explore_range _).1
  limit := (explore_range _).2
  scale := scale_ge _
  ceiling j := by
    split
    next h => exact Nat.mul_le_mul (Nat.div_le_self _ _) h.2.1
    next => exact Nat.zero_le _

def Library.active (N j : ℕ) := j < slots N ∧ P.ready N j
def Library.index {N j : ℕ} (ha : P.active N j) : Fin (P.design N).J := ⟨j,ha.1⟩

theorem Library.admitted (j : ℕ) : ∀ᶠ N in atTop, P.active N j := by
  filter_upwards [slots_large.eventually (eventually_gt_atTop j),
    slots_large.eventually (eventually_ge_atTop (P.menu j).width),
    slots_large.eventually (eventually_ge_atTop (P.menu j).pairs),
    slots_large.eventually (eventually_ge_atTop (P.footprint j))] with N h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

def fractionOfTiles (E : Expert M) (N : ℕ) := (E.tiles (length N):ℝ)/length N
def markerCost (E : Expert M) (x : S) :=
  1/(E.width:ℝ)*(1+2*E.pairs*E.error x)

def Library.bound (j N : ℕ) (d : ℝ) :=
  schedule.cover N*((1-explore (schedule.m N))*
    (fractionOfTiles (P.menu j) N*(P.menu j).pairs - d - onlineLoss N))

theorem Library.bound_eq {N j : ℕ} (h : P.active N j) (d : ℝ) :
    P.bound j N d = (P.design N).guarantee N d ((P.design N).rate (P.index h)) := by
  have he : (P.design N).rate (P.index h) =
      fractionOfTiles (P.menu j) N*(P.menu j).pairs := by
    change (↑(if P.ready N j then (P.menu j).tiles (length N)*(P.menu j).pairs else 0):ℝ) /
      length N = _
    rw [ite_eq_left h.2,Nat.cast_mul,fractionOfTiles]
    ring
  rw [he]
  rfl

theorem Library.bound_limit (j : ℕ) (d : ℝ) :
    Tendsto (fun N => P.bound j N d) atTop (𝓝 ((P.menu j).gross-d)) := by
  have h1 := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub
    (explore_zero.comp schedule.m_grow)
  have h2 := ((((P.menu j).shares schedule).mul_const ((P.menu j).pairs:ℝ)).sub_const d).sub
    online_zero
  have h := schedule.cover_one.mul (h1.mul h2)
  have he : 1/((P.menu j).width:ℝ)*(P.menu j).pairs = (P.menu j).gross := by
    unfold Expert.gross
    ring
  simp only [sub_zero,one_mul,he] at h
  exact h

theorem long_expert (hc : Covers P.menu) {x : S} {r R : ℝ}
    (hf : M.fixed x r) (hR : 0 ≤ R) (hr : R < r)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ j, R < (P.menu j).gross ∧ markerCost (P.menu j) x < δ := by
  have hr' := hR.trans_lt hr
  let ε := δ/(4*r)
  have he : 0 < ε := by unfold ε; positivity
  have hl := tendsto_natCast_atTop_atTop.atTop_mul_const
    (show 0 < r-R by linarith)
  obtain ⟨l,h1,h2,h3,c,hc'⟩ := ((hl.eventually (eventually_gt_atTop 1)).and
    (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (eventually_lt_nhds (show 0 < δ/2 by positivity))).and
      ((eventually_gt_atTop (0:ℕ)).and (hf.2 ε he)))).exists
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr h3
  have hk : 0 < ⌊(l:ℝ)*r⌋₊ := Nat.floor_pos.mpr (by
    linarith only [h1,mul_nonneg hl'.le hR])
  obtain ⟨j,hw,hk',_,hj⟩ := hc x l _ 0 h3 hk c ε hc'
  have hkg : ((P.menu j).pairs:ℝ)/(P.menu j).width ≤ r := by
    rw [hw,hk',div_le_iff₀ hl',mul_comm]
    exact Nat.floor_le (by positivity)
  refine ⟨j,?_,?_⟩
  · rw [Expert.gross,hw,hk',lt_div_iff₀ hl']
    linarith only [h1,Nat.lt_floor_add_one ((l:ℝ)*r)]
  · have hp : 0 ≤ (P.menu j).error x := (M.bounds _ _).1
    have hs := mul_le_mul_of_nonneg_right hkg hp
    unfold ε at hj
    rw [lt_div_iff₀ (by positivity)] at hj
    have hi : 1/((P.menu j).width:ℝ) < δ/2 := by rw [hw]; exact h2
    have hm : markerCost (P.menu j) x = 1/((P.menu j).width:ℝ) +
        2*((P.menu j).pairs/(P.menu j).width:ℝ)*(P.menu j).error x := by
      unfold markerCost
      ring
    rw [hm]
    linarith only [hs,hj,hi]

/-- Counterfactual frame law after summing the history cells. All
individual group errors and candidate yields may be dependent. -/
def PacketWindows (β : ℝ) (x : S) (T : ∀ N, Run (P.design N)) : Prop :=
  ∀ᶠ N in atTop, ∀ j (ha : P.active N j), ∀ t, t < (P.design N).m →
    ∃ F : Frame ((P.menu j).tiles (length N)) (P.menu j).pairs
      (size N) (penalty N) (needed β N),
      Grouped F ∧ F.marginals ((P.menu j).error x) ∧
      (∀ g, ((F.group g).b:ℝ)*(P.menu j).pairs ≤ √(level N:ℝ)) ∧
      (∑ i, (T N).gap t i (P.index ha)) = F.loss/length N

def packetShort (T : ∀ N, Run (P.design N)) (R : ℝ) (N : ℕ) :=
  (T N).short N R

theorem packet_high_probability {β : ℝ} (hβ : 0 < β) (hc : Covers P.menu)
    {x : S} {T : ∀ N, Run (P.design N)} (hw : PacketWindows P β x T)
    {R : ℝ} (hR : 0 ≤ R) (hr : (R:EReal) < M.capacity x) :
    Tendsto (packetShort P T R) atTop (𝓝 0) := by
  obtain ⟨r,hf,hgt⟩ := M.below_capacity hr
  let d := (r-R)/4
  have hd : 0 < d := by unfold d; linarith
  have hd' : R+2*d < r := by unfold d; linarith
  rw [tendsto_order]
  constructor
  · intro b hb
    refine Eventually.of_forall ?_
    intro N
    refine hb.trans_le ?_
    unfold packetShort Run.short
    apply sum_nonneg
    intro w _
    split
    · exact (T N).nonneg w
    · exact le_rfl
  intro ε hε
  obtain ⟨j,hj,hs⟩ := long_expert P hc hf (by positivity) hd'
    (show 0 < ε*d/2 by positivity)
  let E := P.menu j
  let gap := fun N => fractionOfTiles E N*(1+2*E.pairs*E.error x)+excess β N
  have hg : Tendsto gap atTop (𝓝 (markerCost E x)) := by
    have h := ((E.shares schedule).mul_const (1+2*E.pairs*E.error x)).add (excess_zero hβ)
    rw [add_zero] at h
    exact h
  have hq := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp schedule.m_grow).add
    (hg.div_const d)
  rw [zero_add] at hq
  have h1 := hq.eventually (eventually_lt_nhds
    (show markerCost E x/d < ε by rw [div_lt_iff₀ hd]; linarith only [hs,mul_pos hε hd]))
  have h2 := (P.bound_limit j d).eventually
    (eventually_gt_nhds (show R < (P.menu j).gross-d by linarith only [hj,hd]))
  filter_upwards [h1,h2,P.admitted j,sizes_eventually hβ,hw,eventually_gt_atTop (0:ℕ)]
    with N hn hv ha hz ht hN
  rw [P.bound_eq ha] at hv
  refine lt_of_le_of_lt ((T N).comparator (P.index ha) hN hd (δ := gap N) ?_ hv.le) hn
  intro t htime
  obtain ⟨F,hf',hm,_,he⟩ := ht j ha t htime
  rw [he]
  exact site_deficit F hβ hz hf' (Nat.div_le_self _ _) ha.2.2.1 hm

end Packet
end UniversalDistillation
