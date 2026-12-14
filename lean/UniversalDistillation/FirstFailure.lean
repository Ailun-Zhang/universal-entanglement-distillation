module

public import UniversalDistillation.MarkovBridge

/-!
# Irrevocable delivery and the first failed release

The proof uses only a cut at the incoming memory wire. The current
record may contain every available classical outcome, but the rank and
posterior inequalities are imposed after summing out later histories.
The variable alive t h includes virtual success on the first t segments.
Using the full leaf h here is bookkeeping for nested success events.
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

structure Process where
  steps : ℕ
  leaves : ℕ
  cells : ℕ
  alive : ℕ → Fin leaves → ℝ
  record : ℕ → Fin leaves → Fin cells
  issued : ℕ → Fin cells → ℕ
  incoming : ℕ → Fin cells → ℕ
  nonneg : ∀ t h, 0 ≤ alive t h
  decreasing : ∀ i t, i ≤ t → ∀ h, alive t h ≤ alive i h
  total : ∑ h, alive 0 h = 1

variable (P : Process)

def Process.risk := ∑ h, (P.alive 0 h-P.alive P.steps h)

def Process.slice (t : ℕ) (i : Fin P.cells) (s : ℕ) :=
  ∑ h, if P.record t h = i then P.alive s h else 0

def Process.hazard (t : ℕ) (i : Fin P.cells) :=
  P.slice t i t - P.slice t i (t+1)

theorem Process.risk_nonnegative : 0 ≤ P.risk :=
  sum_nonneg (fun h _ => sub_nonneg.mpr (P.decreasing 0 _ (Nat.zero_le _) h))

theorem Process.slice_mono (t : ℕ) (i : Fin P.cells) {a b : ℕ} (h : a ≤ b) :
    P.slice t i b ≤ P.slice t i a := by
  unfold Process.slice
  apply sum_le_sum
  intro w _
  split
  · exact P.decreasing _ _ h _
  · exact le_rfl

theorem Process.hazard_nonnegative (t : ℕ) (i : Fin P.cells) : 0 ≤ P.hazard t i :=
  sub_nonneg.mpr (P.slice_mono t i (Nat.le_succ _))

private theorem sum_slice (t s : ℕ) : (∑ i, P.slice t i s) = ∑ h, P.alive s h := by
  unfold Process.slice
  rw [sum_comm]
  simp

/-- Failure is paid exactly once. The equality is valid also when
nonzero error events in different segments are highly correlated. -/
theorem Process.first_failure :
    (∑ t ∈ range P.steps, ∑ i, P.hazard t i) = P.risk := by
  simp only [Process.hazard,sum_sub_distrib,sum_slice,Process.risk]
  rw [← sum_sub_distrib]
  exact sum_range_sub' (fun t => ∑ h, P.alive t h) P.steps

/-- The marked subbranch has an incoming-wire Schmidt decomposition.
The unrestricted subbranch can additionally use the input segment.
Both are conditional on prior successful releases. -/
structure Cut (P : Process) (b : ℕ) (ζ : ℝ) where
  marked : ℕ → Fin P.cells → ℝ
  loss : ℕ → Fin P.cells → ℝ
  posterior : ∀ t, t < P.steps → ∀ i, ζ*P.slice t i t ≤ marked t i
  loss_nonneg : ∀ t, t < P.steps → ∀ i, 0 ≤ loss t i
  loss_le : ∀ t, t < P.steps → ∀ i, loss t i ≤ P.hazard t i
  markedRank : ∀ t, t < P.steps → ∀ i, Schmidt (P.incoming t i) (P.issued t i)
    (marked t i - loss t i) (loss t i)
  allRank : ∀ t, t < P.steps → ∀ i, Schmidt (P.incoming t i + b) (P.issued t i)
    (P.slice t i (t+1)) (P.hazard t i)

variable {P} {b : ℕ} {ζ : ℝ} (C : Cut P b ζ)

include C in
theorem first_overload (t : ℕ) (ht : t < P.steps) (i : Fin P.cells)
    (hy : P.incoming t i < P.issued t i) :
    ζ * P.slice t i (t+1) ≤ (2-ζ)*P.hazard t i := by
  have h1 := half_barrier (C.markedRank t ht i) (C.loss_nonneg t ht i) hy
  have h2 := C.loss_le t ht i
  unfold Process.hazard at *
  linarith only [C.posterior t ht i,h1,h2]

include C in
theorem excessive (t : ℕ) (ht : t < P.steps) (i : Fin P.cells)
    (hy : P.incoming t i + b < P.issued t i) :
    P.slice t i (t+1) ≤ P.hazard t i := by
  have hh := C.allRank t ht i
  rw [show P.slice t i (t+1) = P.slice t i t - P.hazard t i from
    (sub_sub_cancel _ _).symm] at hh
  have h := half_barrier hh (P.hazard_nonnegative t i) hy
  unfold Process.hazard at *
  linarith only [h]

/-- Number of segments with delivery strictly greater than incoming
memory plus the integer offset d. -/
def Process.count (P : Process) (d : ℕ) (h : Fin P.leaves) : ℝ :=
  ∑ t ∈ range P.steps, if P.incoming t (P.record t h) + d < P.issued t (P.record t h)
    then (1:ℝ) else 0

def Process.acceptedCount (P : Process) (d : ℕ) :=
  ∑ h, P.alive P.steps h * P.count d h

theorem Process.count_nonneg (P : Process) (d : ℕ) (h : Fin P.leaves) :
    0 ≤ P.count d h := by
  unfold Process.count
  apply sum_nonneg
  intro i _
  split <;> norm_num

private theorem weighted_cells (P : Process) (d : ℕ) :
    P.acceptedCount d =
    ∑ t ∈ range P.steps, ∑ i, if P.incoming t i+d < P.issued t i then
      P.slice t i P.steps else 0 := by
  simp only [Process.acceptedCount,Process.count,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  let g := fun i => if P.incoming t i+d < P.issued t i then (1:ℝ) else 0
  have h (i : Fin P.cells) : (if P.incoming t i+d < P.issued t i then
      P.slice t i P.steps else 0) = g i*P.slice t i P.steps := by simp [g,ite_mul]
  simp only [h]
  simp only [Process.slice,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin P.cells)))]
  apply sum_congr rfl
  intro w _
  simp [mul_ite,g,ite_mul]

private theorem hazard_sum (P : Process) (d : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ t, t < P.steps → ∀ i, P.incoming t i + d < P.issued t i →
       a*P.slice t i (t+1) ≤ c*P.hazard t i) :
    a*P.acceptedCount d ≤ c*P.risk := by
  rw [weighted_cells,← P.first_failure]
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro t ht
  apply sum_le_sum
  intro i _
  split
  next hy =>
    exact (mul_le_mul_of_nonneg_left (P.slice_mono t i (mem_range.mp ht)) ha).trans
      (h t (mem_range.mp ht) i hy)
  next =>
    rw [mul_zero]
    exact mul_nonneg hc (P.hazard_nonnegative _ _)

include C in
theorem accepted_overloads (hζ : 0 < ζ) (h1 : ζ ≤ 1) :
    P.acceptedCount 0 ≤ (2-ζ)/ζ * P.risk := by
  have h := hazard_sum P 0 hζ.le (show 0 ≤ 2-ζ by linarith)
    (fun t ht i hi => first_overload C t ht i (by simpa using hi))
  rw [div_mul_eq_mul_div,le_div_iff₀' hζ]
  exact h

include C in
theorem accepted_excesses : P.acceptedCount b ≤ P.risk := by
  simpa using hazard_sum P b zero_le_one zero_le_one
    (fun t ht i hi => by simpa only [one_mul] using excessive C t ht i hi)

end Confirmed
end UniversalDistillation
