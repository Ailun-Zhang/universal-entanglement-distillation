module

public import UniversalDistillation.Pauli
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The unrevealed component of the last two-qubit fault

Each local gate acquires a uniform nonidentity two-qubit Pauli with
probability f. Reveal its reference-register component. Even with that
side information, the remaining discrepancy on the two sides is hidden.
The most likely coincidence is computed exactly.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace LastFault
open Finset Real Filter
open scoped Topology

abbrev Four := Fin 4

def gate (f : ℝ) (r d : Four) := if r = 0 ∧ d = 0 then 1-f else f/15
def register (f : ℝ) (r : Four) := if r = 0 then 1-4*f/5 else 4*f/15
def residual (f : ℝ) := f/(5-4*f)
def hidden (f : ℝ) (r d : Four) :=
  if r = 0 then (if d = 0 then 1-residual f else residual f/3) else 1/4

def peak (f : ℝ) := (1-residual f)^2+(residual f)^2/3

/-- An unnormalized identity, including zero-probability revealed values. -/
theorem conditional_gate {f : ℝ} (hf : f ≤ 1) (r d : Four) :
    gate f r d = register f r * hidden f r d := by
  have hh : 0 < 5-4*f := by linarith
  unfold gate register hidden residual
  generalize he : 5-4*f = z at hh ⊢
  by_cases hr : r = 0 <;> by_cases hd : d = 0 <;>
    simp [hr,hd] <;> field_simp
  all_goals rw [← he]; ring

theorem hidden_total (f : ℝ) (r : Four) : ∑ d, hidden f r d = 1 := by
  rw [Fin.sum_univ_four]
  by_cases hr : r = 0 <;> norm_num [hidden,hr]; ring

theorem residual_range {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    0 ≤ residual f ∧ residual f ≤ 1 := by
  have hh : 0 < 5-4*f := by linarith
  exact ⟨div_nonneg h0 hh.le,(div_le_one hh).mpr (by linarith)⟩

theorem hidden_nonnegative {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) (r d : Four) :
    0 ≤ hidden f r d := by
  obtain ⟨hr,hr'⟩ := residual_range h0 h1
  unfold hidden
  split_ifs <;> linarith

theorem peak_lower (f : ℝ) : 1/4 ≤ peak f := by
  unfold peak
  linarith only [sq_nonneg (4*residual f - 3)]

/-- A global linear lower envelope for the residual error. -/
theorem peak_error {f : ℝ} (hf : f ≤ 1) :
    2*f/5 ≤ 1-peak f := by
  have hh : 0 < 5-4*f := by linarith
  have hid : 1-peak f-2*f/5 = (100-96*f)*f^2/(15*(5-4*f)^2) := by
    unfold peak residual
    generalize he : 5-4*f = z at hh ⊢
    field_simp
    rw [← he]
    ring
  have hp : 0 ≤ 100-96*f := by linarith
  apply sub_nonneg.mp
  rw [hid]
  positivity

theorem peak_range {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : 0 < peak f ∧ peak f ≤ 1 := by
  constructor
  · linarith only [peak_lower f]
  · linarith only [h0,peak_error h1]

def coincidence (f : ℝ) (a b : Four) (π : Equiv.Perm Four) :=
  ∑ d, hidden f a d * hidden f b (π d)

private theorem squared_mass (f : ℝ) (a : Four) : ∑ d, (hidden f a d)^2 ≤ peak f := by
  rw [Fin.sum_univ_four]
  by_cases h : a = 0
  · unfold peak
    exact le_of_eq (by norm_num [hidden,h]; ring)
  · refine le_trans (le_of_eq ?_) (peak_lower f)
    norm_num [hidden,h]

/-- π includes any fixed prior Bell label and correction. The two hidden
data Paulis are independent given the revealed register components. -/
theorem most_likely (f : ℝ) (a b : Four) (π : Equiv.Perm Four) :
    coincidence f a b π ≤ peak f := by
  have ht (d : Four) : 2*(hidden f a d * hidden f b (π d)) ≤
      (hidden f a d)^2 + (hidden f b (π d))^2 := by
    linarith only [sq_nonneg (hidden f a d-hidden f b (π d))]
  have h := sum_le_sum (s := univ) (fun d _ => ht d)
  rw [← Finset.mul_sum,sum_add_distrib,Equiv.sum_comp π (fun j => (hidden f b j)^2)] at h
  unfold coincidence
  linarith only [h,squared_mass f a,squared_mass f b]

theorem peak_attained (f : ℝ) :
    coincidence f 0 0 (Equiv.refl Four) = peak f := by
  rw [coincidence,Fin.sum_univ_four]
  norm_num [hidden,peak]
  ring

end LastFault
end UniversalDistillation
