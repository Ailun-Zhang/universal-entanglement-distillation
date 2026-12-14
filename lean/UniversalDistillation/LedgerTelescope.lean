module

public import UniversalDistillation.MemoryLedger

/-!
# Telescoping the coherent reserve

This finite bound retains an arbitrary success threshold and an incoming
potential at time zero. The same estimate applies to exact flat spectra
and to trajectories with an aggregate spectral defect.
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
variable {P : Process} {N L : ℕ} {W ε : ℝ} (D : Ledger P N L W ε)

def Ledger.base (s : ℝ) :=
  L*((N:ℝ)+D.initial) + P.steps*(s*W)

def Ledger.cost (s : ℝ) :=
  ((L:ℝ)+s)*(P.terminalCost D.defect+P.risk/log 2) +
    L*((P.steps:ℝ)*(2*exp (s*log 2)/log 2*ε))

private theorem telescope (h : Fin P.leaves) :
    (∑ t ∈ range P.steps, ((D.len t:ℝ)+D.potential t h-D.potential (t+1) h)) ≤
      (N:ℝ)+D.initial := by
  have he := sum_range_sub' (fun t => D.potential t h) P.steps
  rw [sum_sub_distrib] at he
  rw [sum_sub_distrib,sum_add_distrib,← Nat.cast_sum,D.total]
  linarith only [he,D.start h,(D.bounds P.steps h).1]

theorem Ledger.path {s : ℝ} (hs : 0 ≤ s) (h : Fin P.leaves) (hh : 0 < P.pass h) :
    ((L:ℝ)+s)*P.output h - D.base s ≤
      ((L:ℝ)+s)*(∑ t ∈ range P.steps, D.extra t (P.record t h)) +
      L*(∑ t ∈ range P.steps, D.fee s t (P.record t h)) := by
  have ht := sum_le_sum (s := range P.steps) (fun t h' => D.at_release hs (mem_range.mp h') h hh)
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,
    sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum] at ht
  rw [Process.output,Ledger.base]
  linarith only [ht,mul_le_mul_of_nonneg_left (telescope D h) (Nat.cast_nonneg (α := ℝ) L)]

private theorem payable {s : ℝ} (hs : 0 ≤ s) :
    ((L:ℝ)+s)*P.terminalCost D.extra + L*P.terminalCost (D.fee s) ≤ D.cost s :=
  add_le_add (mul_le_mul_of_nonneg_left D.extra_budget (by positivity))
    (mul_le_mul_of_nonneg_left (D.fee_budget s) (Nat.cast_nonneg _))

private theorem unpaid_nonneg {s : ℝ} (hs : 0 ≤ s) (h : Fin P.leaves) :
    0 ≤ ((L:ℝ)+s)*(∑ t ∈ range P.steps, D.extra t (P.record t h)) +
      L*(∑ t ∈ range P.steps, D.fee s t (P.record t h)) :=
  add_nonneg (mul_nonneg (by positivity) (sum_nonneg (fun i _ => D.extra_nonnegative i _)))
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun i _ => D.fee_nonnegative s i _)))

/-- Restrict to any submeasure of the final all-pass event. No
subsequent conditioning enters the hypotheses on the cuts. -/
theorem Ledger.weighted {s : ℝ} (hs : 0 ≤ s) (w : Fin P.leaves → ℝ)
    (hw : ∀ h, 0 ≤ w h ∧ w h ≤ P.pass h) :
    (∑ h, w h * (((L:ℝ)+s)*P.output h - D.base s)) ≤ D.cost s := by
  refine le_trans ?_ (payable D hs)
  rw [Process.terminalCost,Process.terminalCost,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro h _
  have hp : 0 ≤ P.pass h := P.nonneg _ _
  rw [mul_left_comm ((L:ℝ)+s),mul_left_comm (L:ℝ),← mul_add]
  have h1 := unpaid_nonneg D hs h
  by_cases hz : 0 < P.pass h
  · exact mul_le_mul_of_nonneg_left (D.path hs h hz) (hw h).1 |>.trans
      (mul_le_mul_of_nonneg_right (hw h).2 h1)
  · have h0 : w h = 0 := le_antisymm ((hw h).2.trans (le_of_not_gt hz)) (hw h).1
    rw [h0,zero_mul]
    exact mul_nonneg hp h1

theorem Ledger.mean {s : ℝ} (hs : 0 ≤ s) :
    ((L:ℝ)+s)*(∑ h, P.pass h*P.output h) ≤ (1-P.risk)*D.base s + D.cost s := by
  have ht := D.weighted hs P.pass (fun _ => ⟨P.nonneg _ _,le_rfl⟩)
  have h (i : Fin P.leaves) : P.pass i*(((L:ℝ)+s)*P.output i) =
      ((L:ℝ)+s)*(P.pass i*P.output i) := by ring
  simp only [mul_sub,h,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,P.pass_mass] at ht
  linarith only [ht]

theorem Ledger.tail {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ ((L:ℝ)+s)*t - D.base s) :
    (((L:ℝ)+s)*t - D.base s)*(P.tail t-P.risk) ≤ D.cost s := by
  let w := fun h => if t ≤ P.output h then P.pass h else 0
  have hw (h : Fin P.leaves) : 0 ≤ w h ∧ w h ≤ P.pass h := by
    have hh : 0 ≤ P.pass h := P.nonneg _ _
    unfold w
    split <;> exact ⟨by linarith,by linarith⟩
  have hz : P.tail t - P.risk ≤ ∑ h, w h := by
    rw [Process.tail,Process.risk,← sum_sub_distrib]
    apply sum_le_sum
    intro h _
    unfold w
    split
    · rw [sub_sub_cancel]; exact le_rfl
    next =>
      rw [zero_sub]
      exact neg_nonpos.mpr (sub_nonneg.mpr (P.decreasing 0 _ (Nat.zero_le _) h))
  refine le_trans (mul_le_mul_of_nonneg_left hz ht) ?_
  refine le_trans ?_ (D.weighted hs w hw)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro h _
  rw [mul_comm _ (w h)]
  by_cases hh : t ≤ P.output h
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl) (hw h).1
  · simp [w,hh]

end Confirmed
end UniversalDistillation
