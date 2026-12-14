module

public import UniversalDistillation.ReceiverSafety
public import UniversalDistillation.ExplicitLibrary

/-!
# One triggered receiver at arbitrary polynomial risk

The controller is fixed before the source is specified. Direct delivery
and the alternative menu use the same frame clock. At most one partially
filled direct frame is charged, after which the weighted menu runs.
A packet waits for its verdict inside the counted quantum memory.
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

def Growth.storage (A : Growth) (β : ℝ) (N : ℕ) :=
  A.allowance β N + slots N + 12

theorem Growth.storage_limit (A : Growth) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => (A.storage β N:ℝ)/(logs N*A.g N)) atTop (𝓝 1) := by
  have ha := A.total_limit hβ
  have hd := ((workspace_limit hβ).add (logs_grow.const_div_atTop 12)).div_atTop
    (tendsto_natCast_atTop_atTop.comp A.unbounded)
  have hb := ha.add hd
  rw [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb ?_ ?_
  · filter_upwards [logs_grow.eventually (eventually_gt_atTop 0)] with N hl
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (by unfold Growth.storage; omega)) (by positivity)
  filter_upwards [logs_grow.eventually (eventually_gt_atTop 0)] with N hl
  have hg := Nat.cast_pos (α := ℝ) |>.mpr (A.positive N)
  have hs : A.storage β N ≤ A.allowance β N + (workspace β N + 12) := by
    unfold Growth.storage workspace
    omega
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs)
    (show 0 ≤ logs N*A.g N by positivity)) ?_
  change _ ≤ (A.allowance β N:ℝ)/(logs N*A.g N) +
    ((workspace β N:ℝ)/logs N + 12/logs N)/A.g N
  push_cast
  field_simp
  exact le_of_eq (by ring)

variable {X : Type*} {M : Delivery.Task X} {P : Packet.Library M}
  {A : Growth} {β : ℝ} {x : X}

structure Receiver (A : Growth) (P : Packet.Library M) (β : ℝ) (x : X) where
  tree : ∀ N, Tree (design A P N)
  gate : ∀ N, Switch (tree N).execute
  direct : ∀ N, (gate N).target = A.directGoal β N
  marginals : Windows A P gate β x
  finalCheck : ∀ N, Checked A N (gate N) β
  crop : ∀ N, 0 < N → (finalCheck N).crop M x

variable (E : Receiver A P β x)

def Receiver.threshold (R : ℝ) :=
  Tendsto (lower A P E.gate R) atTop (𝓝 0)

def Receiver.rate : EReal := ⨆ R : ℝ, ⨆ _ : 0 ≤ R ∧ E.threshold R, (R:EReal)

theorem Receiver.fixed (hβ : 0 < β) {R : ℝ} (hR : 0 ≤ R) (h : E.threshold R) :
    M.fixed x R := by
  refine ⟨hR,?_⟩
  intro ε hε
  unfold Receiver.threshold at h
  have ht := (budget_zero hβ).add h
  rw [add_zero] at ht
  filter_upwards [ht.eventually (eventually_lt_nhds hε),eventually_gt_atTop (0:ℕ)]
    with N hn hN
  obtain ⟨c,hc⟩ := (E.finalCheck N).truncate (E.crop N hN) hN R
  exact ⟨c,lt_of_le_of_lt hc hn⟩

theorem Receiver.optimal (hβ : 0 < β) (hx : M.capacity x ≤ 1) (hc : Covers P.menu) :
    E.rate = M.capacity x := by
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup_of_le r (le_iSup_of_le (E.fixed hβ hr.1 hr.2) le_rfl)
  · have hz : E.threshold 0 := by
      apply tendsto_const_nhds.congr
      intro N
      symm
      unfold lower Switch.short
      apply sum_eq_zero
      intro w _
      rw [mul_zero,ite_eq_right (not_lt_of_ge (Nat.cast_nonneg _))]
    have h0 : 0 ≤ E.rate := le_iSup_of_le 0 (le_iSup_of_le ⟨le_rfl,hz⟩ (by simp))
    by_contra! h
    obtain ⟨r,hr,hc'⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hn := (EReal.coe_pos.mp (h0.trans_lt hr)).le
    have ht : E.threshold r := delivered A P E.gate hβ hx hc E.direct E.marginals hn hc'
    exact (not_le_of_gt hr) (le_iSup_of_le r (le_iSup_of_le ⟨hn,ht⟩ le_rfl))

/-- The single-frame receiver is the first branch of the same rule.
On all inputs up to length 1024 it uses the actual direct output. -/
theorem Receiver.cold {N : ℕ} (hn : 0 < N) (hs : N ≤ 1024)
    (w : Fin (E.tree N).n) :
    (E.gate N).total w = (E.gate N).direct 0 w :=
  (E.gate N).single (A.frame_short hn hs).2 w

/-- Every never-missing direct trajectory retains its full threshold
and never runs the general code. -/
theorem Receiver.clean {N : ℕ} (w : Fin (E.tree N).n)
    (h : ∀ t, t < A.schedule.m N → (E.gate N).on t w = false →
      A.directGoal β N ≤ (E.gate N).direct t w) :
    (∀ t, t ≤ A.schedule.m N → (E.gate N).on t w = false) ∧
    A.schedule.m N * A.directGoal β N ≤ (E.gate N).total w := by
  have hh := (E.gate N).perfect w (by rw [E.direct]; exact h)
  rw [E.direct] at hh
  exact hh

/-- One explicitly indexed menu covers the full qubit benchmark.
The supplied finite implementations carry the direct apparatus, the
branch-conditioned check laws and the legal truncations. -/
theorem unified (C : Packet.Compiler M) (hβ : 0 < β) (hx : ∀ x, M.capacity x ≤ 1)
    (lab : ∀ x, Receiver A C.library β x) :
    (∀ x, (∀ N, 0 < N → ((lab x).finalCheck N).risk ≤ budget β N) ∧
      (lab x).rate = M.capacity x) ∧
    Tendsto (fun N => (A.storage β N:ℝ)/(logs N*A.g N)) atTop (𝓝 1) :=
  ⟨fun x => ⟨fun N hn => ((lab x).finalCheck N).safe hn,
    (lab x).optimal hβ (hx x) C.covers⟩,A.storage_limit hβ⟩

end Controller
end UniversalDistillation
