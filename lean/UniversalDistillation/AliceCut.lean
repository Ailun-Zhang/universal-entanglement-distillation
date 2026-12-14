module

public import UniversalDistillation.FramePrice
public import UniversalDistillation.Kraus
public import UniversalDistillation.Effects

/-!
# Alice-only pinching and the frame converse

Fix a group of b qubits at Alice. All other registers, including Bob's
entire laboratory, are a single spectator R. Averaging phase flips on the
chosen group gives a direct sum of positive blocks. Its dominance over
the original input controls every positive event on that input.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open Matrix Phase
open scoped ComplexOrder

abbrev Joint (b : ℕ) (R : Type*) := Matrix (Word b × R) (Word b × R) ℂ

variable {b : ℕ} {R : Type*}

def sector (ρ : Joint b R) (x : Word b) :=
  ρ.submatrix (fun r => (x,r)) (fun r => (x,r))

def pinched (ρ : Joint b R) : Joint b R :=
  Matrix.of (fun p q => if p.1 = q.1 then ρ p q else 0)

/-- The diagonal term is |x⟩⟨x| tensored with a subnormalized positive
operator on every other register. -/
theorem block_decomposition {ρ : Joint b R} (hp : ρ.PosSemidef) :
    (∀ x, (sector ρ x).PosSemidef) ∧
    pinched ρ = ∑ x : Word b, Matrix.kronecker
      (Matrix.of (fun i j => if i = x ∧ j = x then (1:ℂ) else 0)) (sector ρ x) := by
  refine ⟨fun x => hp.submatrix (fun r => (x,r)),?_⟩
  ext p q
  rw [Matrix.sum_apply,sum_eq_single p.1]
  · by_cases h : p.1 = q.1
    · simp [pinched,Matrix.kroneckerMap_apply,sector,← h]
      rw [h]
    · simp [pinched,Matrix.kroneckerMap_apply,sector,h,Ne.symm h]
  · intro x _ h
    simp [Matrix.kroneckerMap_apply,Ne.symm h]
  · simp

variable [Fintype R] [DecidableEq R]

def phaseMatrix (R : Type*) [DecidableEq R] (w : Word b) : Joint b R :=
  Matrix.diagonal (fun p => (character w p.1 : ℂ))

def conjugatePhase (ρ : Joint b R) (w : Word b) :=
  phaseMatrix R w * ρ * (phaseMatrix R w)ᴴ

private theorem phase_entry (ρ : Joint b R) (w : Word b) (p q : Word b × R) :
    conjugatePhase ρ w p q =
    ((character w p.1 * character w q.1:ℝ):ℂ) * ρ p q := by
  rw [conjugatePhase,phaseMatrix,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  simp only [Pi.star_apply,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem pinching_identity (ρ : Joint b R) :
    ∑ w, conjugatePhase ρ w = ((2:ℝ)^b) • pinched ρ := by
  ext p q
  rw [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,pinched,Matrix.of_apply]
  simp only [phase_entry,← Finset.sum_mul,← Complex.ofReal_sum,phase_diagonal]
  split <;> simp

theorem pinching_dominance {ρ : Joint b R} (hp : ρ.PosSemidef) :
    (((2:ℝ)^b) • pinched ρ - ρ).PosSemidef := by
  have h0 : conjugatePhase ρ 0 = ρ := by
    ext p q
    rw [phase_entry]
    simp [character,Pauli.symp]
  have h : (∑ w ∈ univ.erase (0 : Word b), conjugatePhase ρ w).PosSemidef :=
    Effects.sum_psd _ (fun w _ => hp.mul_mul_conjTranspose_same _)
  rw [sum_erase_eq_sub (mem_univ _),h0,pinching_identity] at h
  exact h

theorem branch_dominance {ρ : Joint b R} (hp : ρ.PosSemidef)
    (E : Joint b R →ₗ[ℝ] ℝ) (he : ∀ A, A.PosSemidef → 0 ≤ E A) :
    E ρ ≤ 2^b*E (pinched ρ) := by
  have hh := he _ (pinching_dominance hp)
  rw [map_sub,map_smul,smul_eq_mul,sub_nonneg] at hh
  exact hh

/-- Finite product decomposition after projecting the other outputs
onto their pass outcomes. The traced-out registers and the Kraus index
may both appear in the term index. The remaining risk is charged to z. -/
structure ProductBranch (y : ℕ) (q z : ℝ) where
  terms : ℕ
  A : Fin terms → Fin (2^y) → ℂ
  B : Fin terms → Fin (2^y) → ℂ
  hit : q = (∑ i, ‖∑ j, A i j*B i j‖^2)/2^y
  risk : (∑ i, (∑ j, ‖A i j‖^2)*(∑ j, ‖B i j‖^2)) - q ≤ z

theorem product_branch {y : ℕ} {q z : ℝ} (P : ProductBranch y q z) :
    ((2:ℝ)^y-1)*q ≤ z := by
  have h := sum_le_sum (s := univ) (fun i _ => product_overlap (P.A i) (P.B i))
  have ht := (eq_div_iff (by positivity : (2:ℝ)^y ≠ 0)).mp P.hit
  linarith only [P.risk,h,ht]

/-- A cut only isolates Alice's frame. No partition of the spectator
register or product structure of the original state is imposed. -/
theorem cut_price {W : Type*} [Fintype W] {ρ : Joint b R} (hp : ρ.PosSemidef)
    (E : W → Joint b R →ₗ[ℝ] ℝ) (he : ∀ w A, A.PosSemidef → 0 ≤ E w A)
    (Y : W → ℕ) (z : W → ℝ) {ε : ℝ} (safe : (∑ w, z w) ≤ ε)
    (mass : (∑ w, E w ρ) ≤ 1)
    (sep : ∀ w, ProductBranch (Y w) (E w (pinched ρ)) (z w)) :
    (∑ w, E w ρ * Y w) ≤ framePrice b ε :=
  weighted_frame _ Y (fun w => he w ρ hp) mass
    (replacement_moment _ _ z Y (fun w => branch_dominance hp (E w) (he w))
      (fun w => product_branch (sep w)) safe)

end Delivery
end UniversalDistillation
