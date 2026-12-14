module
public import UniversalDistillation.Selection

/-!
# Four-group counterexample to dropping the prior

The recursion conditions on a single independent categorical draw. Both
codes always produce a bad tile in the data. A disagreement for either code
has probability 1/8. The remaining test outcomes together have probability
1/4, and recording a data group has probability 1/2. Because λ is shared,
ties do not affect the numerical answer. The Pauli/Bell realization of these
probabilities is given in the paper.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace UniversalDistillation
namespace Counterexample

/-- Remaining draws, first and second disagreement counters, data counter. -/
def moment : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, a, b, u => (9/8)^u * (1/2)^(min a b)
  | n+1, a, b, u =>
    moment n a b (u+1)/2 + moment n a b u/4 +
      moment n (a+1) b u/8 + moment n a (b+1) u/8

theorem four_draws : moment 4 0 0 0 = 78081/65536 := by
  norm_num [moment,min_def]

theorem prior_needed :
    1 < moment 4 0 0 0 ∧ (1/2)*moment 4 0 0 0 < 1 := by
  rw [four_draws]
  norm_num

end Counterexample
end UniversalDistillation
