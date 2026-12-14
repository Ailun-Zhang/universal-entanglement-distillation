module

public import UniversalDistillation.OptimalRate

/-!
# Where equal windows enter the stationary rate proof

A disjoint-port experiment can be represented by a partition of the
earlier measurement effects or by unnormalized states on the fresh window.
For a memory port the partition identity is proved by induction from the
all-input no-back-action law. Only finite sums and additive maps are used.
The additive carrier can be a space of trace-class operators.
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

/-- The functional can be E ↦ ω(E ⊗ F) for a prior-record effect E and
fixed window effect F. Equivalently, apply F to each unnormalized window
state. The reference is evaluated on the whole partition. -/
structure Partition (n : ℕ) (mass : Fin n → ℝ) (reference : ℝ) where
  V : Type
  [add : AddCommMonoid V]
  whole : V
  part : Fin n → V
  eval : V →+ ℝ
  exhaustive : ∑ i, part i = whole
  born : ∀ i, mass i = eval (part i)
  window : eval whole = reference

attribute [instance] Partition.add

theorem Partition.total {n : ℕ} {mass : Fin n → ℝ} {e : ℝ}
    (Q : Partition n mass e) : ∑ i, mass i = e := by
  simp only [Q.born,← map_sum,Q.exhaustive,Q.window]

/-- In a memory channel the joint input x can carry arbitrary signal and
memory correlations. Reducing the output after summing the branches acts
as the *same* map on the preceding memory marginal for every x. The map
following an individual outcome can be different on every history. -/
structure Autonomous (n : ℕ) (mass : Fin n → ℝ) (reference : ℝ) where
  G : Type
  [add : AddCommMonoid G]
  Joint : Type
  calls : ℕ
  τ : G
  advance : G →+ G
  invariant : advance τ = τ
  reduce : Joint → G
  output : ℕ → Fin n → Joint → Fin n → G
  no_action : ∀ t i x, ∑ j, output t i x j = advance (reduce x)
  input : ℕ → Fin n → Joint
  start : ∑ i, reduce (input 0 i) = τ
  link : ∀ t, t < calls → ∀ j, reduce (input (t+1) j) = ∑ i, output t i (input t i) j
  eval : G →+ ℝ
  born : ∀ i, mass i = eval (reduce (input calls i))
  reference_state : eval τ = reference

attribute [instance] Autonomous.add

theorem Autonomous.unconditional {n : ℕ} {mass : Fin n → ℝ} {e : ℝ}
    (Q : Autonomous n mass e) {t : ℕ} (ht : t ≤ Q.calls) :
    ∑ i, Q.reduce (Q.input t i) = Q.τ := by
  induction t with
  | zero => exact Q.start
  | succ t ih =>
    simp only [Q.link t ht]
    rw [sum_comm]
    simp only [Q.no_action,← map_sum,ih (by omega),Q.invariant]

def Autonomous.partition {n : ℕ} {mass : Fin n → ℝ} {e : ℝ}
    (Q : Autonomous n mass e) : Partition n mass e where
  V := Q.G
  whole := Q.τ
  part i := Q.reduce (Q.input Q.calls i)
  eval := Q.eval
  exhaustive := Q.unconditional le_rfl
  born := Q.born
  window := Q.reference_state

variable {S : Type*} {M : Task S} {P : Portfolio M}

def Frame.piece {E : Expert M} {B s n : ℕ} (W : Frame E B s n)
    (d : Fin (E.tiles B)) (i : Fin n) :=
  ∑ x, W.p i x * (if x d = 0 then (0:ℝ) else 1)

/-- A source or stationary-environment channel supplies a partition on
each tile. An autonomous-memory channel supplies a conserved flow. No
joint measurement for two unchosen codes is part of this interface. -/
def LocalExperiments (P : Portfolio M) (x : S) (T : ∀ N, Run (P.design N))
    (Law : ∀ n : ℕ, (Fin n → ℝ) → ℝ → Type 1) : Prop :=
  ∀ (N j : ℕ) (ha : P.active N j), ∀ t, t < P.clock.m N →
    ∃ W : Frame (P.menu j) (P.clock.B N) (P.clock.s N) (T N).n,
      (∀ i, (T N).gap t i (P.slot ha) = W.meanGap i) ∧
      (∀ d, Nonempty (Law (T N).n (W.piece d) ((P.menu j).error x)))

theorem stationary_windows {x : S} {T : ∀ N, Run (P.design N)}
    (h : LocalExperiments P x T Partition) : Windows P x T := by
  intro N j ha t ht
  obtain ⟨W,hW,hp⟩ := h N j ha t ht
  refine ⟨W,hW,?_⟩
  intro d
  obtain ⟨Q⟩ := hp d
  exact Q.total.le

theorem autonomous_windows {x : S} {T : ∀ N, Run (P.design N)}
    (h : LocalExperiments P x T Autonomous) : Windows P x T := by
  apply stationary_windows
  intro N j ha t ht
  obtain ⟨W,hW,hp⟩ := h N j ha t ht
  refine ⟨W,hW,?_⟩
  intro d
  obtain ⟨Q⟩ := hp d
  exact ⟨Q.partition⟩

/-- Q is defined by all fixed finite adaptive strategies in the task.
The same online weights can be used for every invariant initial state
and interaction in the prescribed task. -/
theorem adaptive_capacity {x : S} {T : ∀ N, Run (P.design N)}
    (hmenu : Covers P.menu) (h : LocalExperiments P x T Autonomous)
    (V : ∀ N, Verified (T N) (P.clock.s N))
    (hc : ∀ N, 0 < N → CanCrop M x N (V N)) :
    pLiminf P T = M.capacity x :=
  optimal hmenu (autonomous_windows h) V hc

theorem stationary_capacity {x : S} {T : ∀ N, Run (P.design N)}
    (hmenu : Covers P.menu) (h : LocalExperiments P x T Partition)
    (V : ∀ N, Verified (T N) (P.clock.s N))
    (hc : ∀ N, 0 < N → CanCrop M x N (V N)) :
    pLiminf P T = M.capacity x :=
  optimal hmenu (stationary_windows h) V hc

end Delivery
end UniversalDistillation
