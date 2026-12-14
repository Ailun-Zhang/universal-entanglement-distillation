module

public import UniversalDistillation.InstrumentRate

/-!
# Adaptive access to an unknown interaction on separable ports

Topologize a device by its answers on a countable dense family at
each port. Contractivity upgrades continuity on these probes to continuity
on moving inputs, including inputs produced by earlier calls. A port can
include a spectator system, a classical transcript, or a memory. No
uniform topology over all strategies is required.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open TopologicalSpace

variable {S : Type*}

/-- The countable addresses can index different finite call patterns
and ancillary registers. The readout maps may depend on the device.
A preparation is a port whose input is a singleton. -/
structure Device (S : Type*) where
  In : ℕ → Type
  Out : ℕ → Type
  [im : ∀ i, PseudoMetricSpace (In i)]
  [om : ∀ i, PseudoMetricSpace (Out i)]
  [si : ∀ i, SeparableSpace (In i)]
  [so : ∀ i, SeparableSpace (Out i)]
  [ni : ∀ i, Nonempty (In i)]
  call : S → ∀ i, In i → Out i
  contract : ∀ s i a b, dist (call s i a) (call s i b) ≤ dist a b

attribute [instance] Device.im Device.om Device.si Device.so Device.ni

variable (V : Device S)

def Device.probes (s : S) (i j : ℕ) := V.call s i (denseSeq (V.In i) j)

/-- Earlier feedback can change the next input along a converging
sequence of devices. One nearby fixed probe controls both calls. -/
theorem Device.moving [TopologicalSpace S] (ht : Continuous V.probes)
    (i : ℕ) {a : S → V.In i} (ha : Continuous a) :
    Continuous (fun s => V.call s i (a s)) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  have h4 : 0 < ε/4 := by positivity
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (V.In i)) (a s) (ε/4) h4
  let v := denseSeq (V.In i) j
  have hfix : Continuous (fun s => V.call s i v) :=
    (continuous_apply j).comp ((continuous_apply i).comp ht)
  filter_upwards [Metric.tendsto_nhds.mp (ha.tendsto s) _ h4,
    Metric.tendsto_nhds.mp (hfix.tendsto s) _ h4] with x hx hy
  have h₁ := dist_triangle (V.call x i (a x)) (V.call x i v) (V.call s i (a s))
  have h₂ := dist_triangle (V.call x i v) (V.call s i v) (V.call s i (a s))
  have h₃ := V.contract x i (a x) v
  have h₄ := V.contract s i v (a s)
  have h₅ := dist_triangle (a x) (a s) v
  rw [dist_comm v] at h₄
  change dist (a s) v < ε/4 at hj
  linarith only [hx,hy,hj,h₁,h₂,h₃,h₄,h₅]

/-- A finite causal strategy. The wires may update private registers or
condition on the classical record included in the port. -/
structure Wiring where
  length : ℕ
  addr : ℕ → ℕ
  start : V.In (addr 0)
  wire : ∀ t, V.Out (addr t) → V.In (addr (t+1))
  stable : ∀ t, t < length → Continuous (wire t)
  read : V.Out (addr length) → ℝ
  final : Continuous read

variable {V} (W : Wiring V)

def Wiring.feed : (t : ℕ) → S → V.In (W.addr t)
  | 0, _ => W.start
  | t+1, s => W.wire t (V.call s (W.addr t) (Wiring.feed t s))

def Wiring.result (s : S) :=
  W.read (V.call s (W.addr W.length) (W.feed W.length s))

theorem Wiring.continuous [TopologicalSpace S] (h : Continuous V.probes) :
    Continuous W.result := by
  have step (t : ℕ) (ht : t ≤ W.length) : Continuous (W.feed t) := by
    induction t with
    | zero =>
      rw [show W.feed 0 = fun _ => W.start from rfl]
      exact continuous_const
    | succ t ih =>
      exact (W.stable t ht).comp (V.moving h (W.addr t) (ih (by omega)))
  exact W.final.comp (V.moving h _ (step _ le_rfl))

/-- For each fixed adaptive code there is a finite wiring on the common
ports. The resulting universal portfolio is chosen before the device.
Only the response kernels are device dependent. -/
theorem adaptive_protocol (M : Task S) (V : Device S)
    (wiring : ∀ n k (c : M.Code n k), ∃ W : Wiring V, M.err c = W.result)
    (F : Schedule) (extra : ℕ → ℕ → ℕ)
    (lab : ∀ P : Portfolio M, ∀ x, Laboratory P x) :
    ∃ P : Portfolio M, P.clock = F ∧ P.extra = extra ∧ Covers P.menu ∧
      ∀ x, (∀ N, 0 < N → ((lab P x).experiment.verified N).risk ≤ 1/(N:ℝ)^2) ∧
        pLiminf P (lab P x).experiment.paths = M.capacity x := by
  let _ : TopologicalSpace S := TopologicalSpace.induced V.probes inferInstance
  let _ : SecondCountableTopology S :=
    TopologicalSpace.secondCountableTopology_induced S _ V.probes
  have ht : Continuous V.probes := continuous_induced_dom
  refine online_from_instruments M ?_ F extra lab
  intro n k c
  obtain ⟨W,hW⟩ := wiring n k c
  rw [hW]
  exact W.continuous ht

end Delivery
end UniversalDistillation
