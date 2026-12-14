module

public import UniversalDistillation.ConfirmedMoment

/-!
# Charging the entropy of conditional success

The probability of passing a release can be strictly between zero and
one even in a fully refined trajectory. Charge minus its binary logarithm
to the surviving mass. The telescoping first-failure budget pays this
entire charge. A zero-survival cell contributes zero.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Confirmed
open Finset Real Filter Online
open scoped Topology

variable {P : Process}

/-- Conditional log loss in bits. The zero branch has no through-current
or terminal success mass. -/
def logLoss (u v : ℝ) := if 0 < v then log (u/v)/log 2 else 0

theorem loss_nonneg {u v : ℝ} (hle : v ≤ u) : 0 ≤ logLoss u v := by
  unfold logLoss
  split
  next hp =>
    exact div_nonneg (log_nonneg ((one_le_div hp).mpr hle))
      (log_pos (by norm_num)).le
  next => exact le_rfl

theorem log_payment {u v : ℝ} (hv : 0 ≤ v) (hle : v ≤ u) :
    v*logLoss u v ≤ (u-v)/log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold logLoss
  split
  next h =>
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ h2.le
    have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (h.trans_le hle) h)) hv
    rw [mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at hh
    exact hh
  next => rw [mul_zero]; exact div_nonneg (sub_nonneg.mpr hle) h2.le

def Process.adjustment (P : Process) (t : ℕ) (i : Fin P.cells) :=
  logLoss (P.slice t i t) (P.slice t i (t+1))

def Process.terminalCost (P : Process) (f : ℕ → Fin P.cells → ℝ) :=
  ∑ h, P.pass h * ∑ t ∈ range P.steps, f t (P.record t h)

theorem terminal_by_cell (P : Process) (f : ℕ → Fin P.cells → ℝ) :
    P.terminalCost f =
      ∑ t ∈ range P.steps, ∑ i, f t i * P.slice t i P.steps := by
  rw [Process.terminalCost]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [Process.slice,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin P.cells)))]
  apply sum_congr rfl
  intro h _
  simp [mul_ite,Process.pass,mul_comm]

theorem Process.slice_nonnegative (P : Process) (t : ℕ) (i : Fin P.cells) (a : ℕ) :
    0 ≤ P.slice t i a := by
  unfold Process.slice
  apply sum_nonneg
  intro h _
  split
  · exact P.nonneg _ _
  · exact le_rfl

theorem terminal_le_cell (P : Process) (h : Fin P.leaves) {t : ℕ} (ht : t < P.steps) :
    P.pass h ≤ P.slice t (P.record t h) (t+1) := by
  refine le_trans (P.decreasing (t+1) P.steps ht h) ?_
  let f := fun v => if P.record t v = P.record t h then P.alive (t+1) v else 0
  have hn (v : Fin P.leaves) : 0 ≤ f v := by
    unfold f
    split
    · exact P.nonneg _ _
    · exact le_rfl
  have he := single_le_sum (f := f) (fun v _ => hn v) (mem_univ h)
  exact (show P.alive (t+1) h = f h from (ite_eq_left rfl).symm).trans_le he

theorem adjustment_budget (P : Process) :
    P.terminalCost P.adjustment ≤ P.risk / log 2 := by
  rw [terminal_by_cell,← P.first_failure,div_eq_mul_inv]
  simp only [Finset.sum_mul]
  apply sum_le_sum
  intro t ht
  apply sum_le_sum
  intro i _
  have hv := P.slice_nonnegative t i (t+1)
  have hle := P.slice_mono t i (Nat.le_succ t)
  rw [mul_comm,← div_eq_mul_inv]
  exact le_trans (mul_le_mul_of_nonneg_right (P.slice_mono t i (mem_range.mp ht))
    (loss_nonneg hle)) (log_payment hv hle)

/-- For positive through-current mass v, v ≤ u 2^d implies that
d plus the conditional log loss is nonnegative. -/
theorem dimension_slack {u v d : ℝ} (hv : 0 < v) (hle : v ≤ u)
    (h : v ≤ u*exp (d*log 2)) : 0 ≤ d+logLoss u v := by
  have hu := hv.trans_le hle
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hh := Real.log_le_log hv h
  rw [Real.log_mul hu.ne' (exp_pos _).ne',Real.log_exp] at hh
  rw [logLoss,ite_eq_left hv,Real.log_div hu.ne' hv.ne']
  field_simp
  linarith only [hh]

end Confirmed
end UniversalDistillation
