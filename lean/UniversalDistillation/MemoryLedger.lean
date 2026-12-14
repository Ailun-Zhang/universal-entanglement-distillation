module

public import UniversalDistillation.LogCharge

/-!
# Spectral deficits at confirmed cuts

A comparison input can differ from the actual stream on one interval.
Its failure budget is paid separately for each such comparison. On a
passing record the memory potential telescopes. A possible mismatch
between the incoming and outgoing spectral measures is charged explicitly.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Confirmed
open Finset Real Filter Online
open scoped Topology

variable {P : Process} {N L : ℕ} {W ε : ℝ}

/-- The potential need not be integer valued. The defect can pay a
spectral width. The dimension inequality and the single-interval
replacement cost are the local physical hypotheses. -/
structure Ledger (P : Process) (N L : ℕ) (W ε : ℝ) where
  len : ℕ → ℕ
  total : ∑ t ∈ range P.steps, len t = N
  length : ∀ t, t < P.steps → len t ≤ L
  potential : ℕ → Fin P.leaves → ℝ
  bounds : ∀ t h, 0 ≤ potential t h ∧ potential t h ≤ W
  initial : ℝ
  start : ∀ h, potential 0 h ≤ initial
  defect : ℕ → Fin P.cells → ℝ
  nonneg : ∀ t i, 0 ≤ defect t i
  raw : ℕ → Fin P.cells → ℝ
  balance : ∀ t, t < P.steps → ∀ h, 0 < P.pass h →
    raw t (P.record t h) = len t + potential t h - potential (t+1) h -
      P.issued t (P.record t h) + defect t (P.record t h)
  dimension : ∀ t, t < P.steps → ∀ i,
    P.slice t i (t+1) ≤ P.slice t i t * exp (raw t i*log 2)
  failure : ℕ → Fin P.cells → ℝ
  positive : ∀ t i, 0 ≤ failure t i
  comparison : ∀ t, t < P.steps → ∀ i, W < P.issued t i →
    P.slice t i (t+1)*exp (-((raw t i+P.adjustment t i)*log 2)) ≤ 2*failure t i
  budget : ∀ t, t < P.steps → ∑ i, failure t i ≤ ε

variable (D : Ledger P N L W ε)

def Ledger.deficit (t : ℕ) (i : Fin P.cells) := D.raw t i + P.adjustment t i
def Ledger.extra (t : ℕ) (i : Fin P.cells) := D.defect t i + P.adjustment t i

def Ledger.fee (s : ℝ) (t : ℕ) (i : Fin P.cells) :=
  if W < P.issued t i then exp ((s-D.deficit t i)*log 2)/log 2 else 0

theorem Ledger.extra_nonnegative (t : ℕ) (i : Fin P.cells) : 0 ≤ D.extra t i :=
  add_nonneg (D.nonneg t i) (loss_nonneg (P.slice_mono t i (Nat.le_succ t)))

theorem Ledger.fee_nonnegative (s : ℝ) (t : ℕ) (i : Fin P.cells) : 0 ≤ D.fee s t i := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold Ledger.fee
  split
  · positivity
  · exact le_rfl

theorem Ledger.balance_on_pass {t : ℕ} (ht : t < P.steps) (h : Fin P.leaves) (hh : 0 < P.pass h) :
    D.deficit t (P.record t h) =
      D.len t + D.potential t h - D.potential (t+1) h -
        P.issued t (P.record t h) + D.extra t (P.record t h) := by
  rw [Ledger.deficit,D.balance t ht h hh,Ledger.extra,add_assoc]

theorem Ledger.deficit_nonnegative {t : ℕ} (ht : t < P.steps) (h : Fin P.leaves)
    (hh : 0 < P.pass h) : 0 ≤ D.deficit t (P.record t h) :=
  dimension_slack (hh.trans_le (terminal_le_cell P h ht))
    (P.slice_mono t (P.record t h) (Nat.le_succ t)) (D.dimension t ht _)

private theorem fee_cell (s : ℝ) (t : ℕ) (ht : t < P.steps) (i : Fin P.cells) :
    D.fee s t i * P.slice t i P.steps ≤
      (2*exp (s*log 2)/log 2)*D.failure t i := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp := D.positive t i
  refine le_trans (mul_le_mul_of_nonneg_left
    (P.slice_mono t i (show t+1 ≤ P.steps from ht)) (D.fee_nonnegative s t i)) ?_
  rw [Ledger.fee]
  split
  next hy =>
    rw [sub_mul,sub_eq_add_neg,Real.exp_add]
    have hh : P.slice t i (t+1)*exp (-(D.deficit t i*log 2)) ≤ 2*D.failure t i :=
      D.comparison t ht i hy
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ h2.le
    linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos (s*log 2)).le]
  next => rw [zero_mul]; positivity

theorem Ledger.fee_budget (s : ℝ) :
    P.terminalCost (D.fee s) ≤ (P.steps:ℝ)*(2*exp (s*log 2)/log 2*ε) := by
  rw [terminal_by_cell,← nsmul_eq_mul]
  conv_rhs => lhs; rw [← card_range P.steps]
  rw [← sum_const]
  apply sum_le_sum
  intro t ht
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.budget t (mem_range.mp ht))
    (show 0 ≤ 2*exp (s*log 2)/log 2 by positivity))
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => fee_cell D s t (mem_range.mp ht) i

theorem Ledger.extra_budget :
    P.terminalCost D.extra ≤ P.terminalCost D.defect + P.risk/log 2 := by
  have h : P.terminalCost D.extra = P.terminalCost D.defect + P.terminalCost P.adjustment := by
    simp only [Process.terminalCost,Ledger.extra,sum_add_distrib,mul_add]
  rw [h]
  exact add_le_add le_rfl (adjustment_budget P)

private theorem fee_threshold (s d : ℝ) : s ≤ d + exp ((s-d)*log 2)/log 2 := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (Real.log_pos (by norm_num))]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- Two simultaneous charges, combined before taking expectations.
The choice s=β log₂ N makes the fee per interval bounded at risk N⁻ᵝ. -/
theorem Ledger.at_release {s : ℝ} (hs : 0 ≤ s) {t : ℕ} (ht : t < P.steps)
    (h : Fin P.leaves) (hh : 0 < P.pass h) :
    ((L:ℝ)+s)*P.issued t (P.record t h) ≤
      L*(D.len t + D.potential t h-D.potential (t+1) h) + s*W +
      ((L:ℝ)+s)*D.extra t (P.record t h) + L*D.fee s t (P.record t h) := by
  have hd := D.deficit_nonnegative ht h hh
  have he := D.balance_on_pass ht h hh
  have hlo : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have h0 := D.extra_nonnegative t (P.record t h)
  by_cases hy : W < P.issued t (P.record t h)
  · have hpay : s ≤ D.deficit t (P.record t h) + D.fee s t (P.record t h) := by
      rw [Ledger.fee,ite_eq_left hy]
      exact fee_threshold _ _
    have hlen : (D.len t:ℝ) ≤ L := Nat.cast_le.mpr (D.length t ht)
    have hlocal : (P.issued t (P.record t h):ℝ) ≤
        L+W+D.extra t (P.record t h) := by
      linarith only [hd,he,hlen,(D.bounds t h).2,(D.bounds (t+1) h).1]
    linarith only [congrArg ((L:ℝ) * ·) he,mul_le_mul_of_nonneg_left hpay hlo,
      mul_le_mul_of_nonneg_left hlocal hs]
  · linarith only [congrArg ((L:ℝ) * ·) he,mul_nonneg hlo hd,
      mul_le_mul_of_nonneg_left (le_of_not_gt hy) hs,
      mul_nonneg hs h0,mul_nonneg hlo (D.fee_nonnegative s t (P.record t h))]

end Confirmed
end UniversalDistillation
