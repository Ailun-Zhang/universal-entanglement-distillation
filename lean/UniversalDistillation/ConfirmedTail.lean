module

public import UniversalDistillation.FirstFailure

/-!
# A one-wire finite lower bound under confirmed release

Successful reports beyond the sum of incoming memory widths require
repeated incursions into the marked-segment hazard. Very large reports
from a single segment spend an entire additional failure budget.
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

variable (P : Process)

def Process.output (h : Fin P.leaves) : ℝ :=
  ∑ t ∈ range P.steps, (P.issued t (P.record t h) : ℝ)

def Process.carried (h : Fin P.leaves) : ℝ :=
  ∑ t ∈ range P.steps, (P.incoming t (P.record t h) : ℝ)

def Process.tail (t : ℝ) := ∑ h, if t ≤ P.output h then P.alive 0 h else 0

def Process.excessMass (t : ℝ) :=
  ∑ h, if t + P.carried h ≤ P.output h then P.alive 0 h else 0

private theorem two_cases (b : ℕ) (h : Fin P.leaves) :
    P.output h ≤ P.carried h + b * P.count 0 h ∨ 1 ≤ P.count b h := by
  by_cases hcap : ∀ t ∈ range P.steps, P.issued t (P.record t h) ≤ P.incoming t (P.record t h)+b
  · left
    rw [Process.output,Process.carried,Process.count,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    split
    next =>
      rw [mul_one]
      exact_mod_cast hcap t ht
    next hle =>
      rw [mul_zero,add_zero]
      exact_mod_cast (show P.issued t (P.record t h) ≤ P.incoming t (P.record t h) by omega)
  · right
    push Not at hcap
    obtain ⟨t,ht,hgt⟩ := hcap
    let f := fun j => if P.incoming j (P.record j h)+b < P.issued j (P.record j h)
      then (1:ℝ) else 0
    have hs := single_le_sum (f := f) (fun j _ => show 0 ≤ f j by unfold f; split <;> norm_num) ht
    exact (show (1:ℝ) = f t from (ite_eq_left hgt).symm).trans_le hs

private theorem pointwise (b : ℕ) {t : ℝ} (ht : 0 ≤ t) (h : Fin P.leaves) :
    t * (if t+P.carried h ≤ P.output h then P.alive 0 h else 0) ≤
      t*(P.alive 0 h-P.alive P.steps h) +
      b*(P.alive P.steps h*P.count 0 h) + t*(P.alive P.steps h*P.count b h) := by
  have hp := P.nonneg P.steps h
  have he := mul_nonneg ht (sub_nonneg.mpr (P.decreasing 0 _ (Nat.zero_le P.steps) h))
  have hs := mul_nonneg ht (mul_nonneg hp (P.count_nonneg b h))
  have ho := mul_nonneg (Nat.cast_nonneg (α := ℝ) b)
    (mul_nonneg hp (P.count_nonneg 0 h))
  split
  next hh =>
    rcases two_cases P b h with hu | hu
    · have h1 : t ≤ b*P.count 0 h := by linarith only [hh,hu]
      linarith only [mul_le_mul_of_nonneg_left h1 hp,hs]
    · linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg ht hp),ho]
  next => rw [mul_zero]; exact add_nonneg (add_nonneg he ho) hs

variable {P} {b : ℕ} {ζ : ℝ} (C : Cut P b ζ)

include C in
/-- A path-dependent charge is allowed for the incoming link of every
segment. The excess event itself may put weight on any later outcomes. -/
theorem excess_tail (hζ : 0 < ζ) (h1 : ζ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    t*(P.excessMass t-2*P.risk) ≤ b*((2-ζ)/ζ)*P.risk := by
  have h := sum_le_sum (s := univ) (fun i _ => pointwise P b ht i)
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum] at h
  change t*P.excessMass t ≤ t*P.risk + b*P.acceptedCount 0 + t*P.acceptedCount b at h
  have h₂ := mul_le_mul_of_nonneg_left (accepted_overloads C hζ h1) (Nat.cast_nonneg (α := ℝ) b)
  have h₃ := mul_le_mul_of_nonneg_left (accepted_excesses C) ht
  linarith only [h,h₂,h₃]

include C in
/-- For a deterministic upper bound W on the sum of incoming widths,
any specified target t above W must pay the first-failure charge. -/
theorem confirmed_tail (hζ : 0 < ζ) (h1 : ζ ≤ 1) {t W : ℝ}
    (hc : ∀ h, P.carried h ≤ W) :
    max 0 (t-W) * (P.tail t-2*P.risk) ≤ b*((2-ζ)/ζ)*P.risk := by
  by_cases h : t ≤ W
  · rw [max_eq_left (sub_nonpos.mpr h),zero_mul]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) hζ.le))
      P.risk_nonnegative
  have hp : 0 ≤ t-W := sub_nonneg.mpr (le_of_not_ge h)
  have he : P.tail t ≤ P.excessMass (t-W) := by
    unfold Process.tail Process.excessMass
    apply sum_le_sum
    intro i _
    split
    next hi =>
      rw [ite_eq_left (show t-W+P.carried i ≤ P.output i by linarith only [hi,hc i])]
    next =>
      split
      · exact P.nonneg _ _
      · exact le_rfl
  rw [max_eq_right hp]
  refine le_trans ?_ (excess_tail C hζ h1 hp)
  exact mul_le_mul_of_nonneg_left (sub_le_sub he le_rfl) hp

theorem fixed_wires (P : Process) {q : ℕ}
    (hq : ∀ t, t < P.steps → ∀ i, P.incoming t i ≤ q) (h : Fin P.leaves) :
    P.carried h ≤ P.steps * (q:ℝ) := by
  have hh := sum_le_sum (s := range P.steps)
    (fun t ht => Nat.cast_le (α := ℝ) |>.mpr (hq t (mem_range.mp ht) (P.record t h)))
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  exact hh

end Confirmed
end UniversalDistillation
