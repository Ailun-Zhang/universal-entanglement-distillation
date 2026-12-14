module

public import UniversalDistillation.Walsh

/-!
# Bell overlap for product Kraus branches

A branch is represented by its two local complex matrices. Their input
columns are indexed by the computational basis of K qubits. At output
length y each matrix has 2^y rows. No normalization is imposed on an
individual branch. The table sums below are over normalized phase Bell
inputs and allow postselection on a length or branch.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset

variable {K y : ℕ}

/-- Bell's unnormalized diagonal amplitude on a product vector. -/
theorem product_overlap {D : Type*} [Fintype D] (a b : D → ℂ) :
    ‖∑ i, a i*b i‖^2 ≤ (∑ i, ‖a i‖^2)*(∑ i, ‖b i‖^2) := by
  have h := norm_sum_le univ (fun i => a i*b i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖a i‖) (fun i => ‖b i‖))

abbrev Local (K y : ℕ) := Fin (2^y) → Word K → ℂ

/-- Bell pass probability including the branch probability. The factor
2^(-K) for the normalized input is already present in intensity. -/
def branchPass (A B : Local K y) (w : Word K) :=
  intensity (fun x => ∑ i, A i x*B i x) w / 2^y

/-- The full squared norm of the branch output on a phase Bell input. -/
def branchMass (A B : Local K y) (w : Word K) :=
  ∑ i, ∑ j, intensity (fun x => A i x*B j x) w

theorem pass_nonneg (A B : Local K y) (w : Word K) : 0 ≤ branchPass A B w := by
  unfold branchPass intensity
  positivity

private lemma diagonal_bound (v : Fin (2^y) → ℂ) :
    ‖∑ i, v i‖^2 ≤ (2:ℝ)^y * ∑ i, ‖v i‖^2 := by
  simpa using product_overlap (fun _ => 1) v

theorem pass_le_mass (A B : Local K y) (w : Word K) :
    branchPass A B w ≤ branchMass A B w := by
  have cross : amplitude (fun x => ∑ i, A i x*B i x) w =
      ∑ i, amplitude (fun x => A i x*B i x) w := by
    simp only [amplitude,mul_sum]
    rw [sum_comm]
  have hd := diagonal_bound (y := y) (fun i => amplitude (fun x => A i x*B i x) w)
  have hm : (∑ i, intensity (fun x => A i x*B i x) w) ≤ branchMass A B w := by
    apply sum_le_sum
    intro i _
    exact single_le_sum (f := fun j => intensity (fun x => A i x*B j x) w)
      (fun _ _ => by unfold intensity; positivity) (mem_univ i)
  refine le_trans ?_ hm
  simp only [branchPass,intensity,cross,div_eq_mul_inv,← sum_mul]
  field_simp
  linarith only [hd]

/-- The dimension factor belongs inside the inequality for an exact
output branch. Applying this after selecting only some input words
would invalidate Parseval. -/
theorem product_kraus (A B : Local K y) :
    (2:ℝ)^y * (∑ w, branchPass A B w) ≤ ∑ w, branchMass A B w := by
  have hp : (2:ℝ)^y * (∑ w, branchPass A B w) =
      ∑ x, ‖∑ i, A i x*B i x‖^2 := by
    simp only [branchPass,div_eq_mul_inv,← Finset.sum_mul,parseval]
    field_simp
  have hm : (∑ w, branchMass A B w) = ∑ x, ∑ i, ∑ j, ‖A i x * B j x‖^2 := by
    unfold branchMass
    rw [sum_comm,sum_comm (s := (univ : Finset (Word K)))
      (f := fun x i => ∑ j, ‖A i x * B j x‖^2)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm,sum_comm (s := (univ : Finset (Word K)))
      (f := fun x j => ‖A i x * B j x‖^2)]
    simp only [parseval]
  rw [hp,hm]
  apply sum_le_sum
  intro x _
  have h := product_overlap (fun i => A i x) (fun j => B j x)
  rw [Finset.sum_mul_sum] at h
  simpa only [norm_mul,mul_pow] using h

end Phase
end UniversalDistillation
