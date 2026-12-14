module

public import UniversalDistillation.StationaryWindows
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Disjoint quantum instruments and Bell dephasing

The finite-dimensional calculation keeps an arbitrary reference. A
Kraus family acts on the earlier port only. The state remaining after
summing its records is computed entry by entry. The second calculation
removes every off-diagonal logical Bell block while preserving references.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open Pauli Hashing

variable {A B R : Type} [Fintype A] [Fintype B] {n : ℕ}

def reduceEarlier (ρ : Matrix (A × R) (A × R) ℂ) : Matrix R R ℂ :=
  Matrix.of fun x y => ∑ a, ρ (a,x) (a,y)

/-- Output index b can include the private Kraus index as well as any
discarded earlier register. The index i is the retained history. -/
def reducedRecord (K : Fin n → B → A → ℂ)
    (ρ : Matrix (A × R) (A × R) ℂ) (i : Fin n) : Matrix R R ℂ :=
  Matrix.of fun x y => ∑ p : A × A,
    (∑ b, K i b p.1 * star (K i b p.2))*ρ (p.1,x) (p.2,y)

/-- Nonselective preservation of the untouched marginal. No assumption
of a product input, positivity, or a commuting environment is needed. -/
theorem untouched [DecidableEq A] (K : Fin n → B → A → ℂ)
    (hK : ∀ a b, (∑ i, ∑ j, K i j a * star (K i j b)) = if a = b then 1 else 0)
    (ρ : Matrix (A × R) (A × R) ℂ) :
    ∑ i, reducedRecord K ρ i = reduceEarlier ρ := by
  ext x y
  simp only [Matrix.sum_apply,reducedRecord,reduceEarlier,Matrix.of_apply]
  rw [sum_comm]
  simp only [← Finset.sum_mul,hK]
  rw [Fintype.sum_prod_type]
  simp [ite_mul]

/-- A finite Kraus witness discharges the partition interface used in
stationary_capacity. Equal translated windows are the hypothesis hwin. -/
def kraus_partition [DecidableEq A] (K : Fin n → B → A → ℂ)
    (hK : ∀ a b, (∑ i, ∑ j, K i j a * star (K i j b)) = if a = b then 1 else 0)
    (ρ : Matrix (A × R) (A × R) ℂ) (τ : Matrix R R ℂ) (hwin : reduceEarlier ρ = τ)
    (F : Matrix R R ℂ →+ ℝ) :
    Partition n (fun i => F (reducedRecord K ρ i)) (F τ) where
  V := Matrix R R ℂ
  whole := τ
  part := reducedRecord K ρ
  eval := F
  exhaustive := (untouched K hK ρ).trans hwin
  born _ := rfl
  window := rfl

variable {k : ℕ}

def phaseSign (p x : Label k) := 1 - 2 * disagree p x

private theorem character_product (p x y : Label k) :
    phaseSign p x * phaseSign p y = phaseSign p (x+y) := by
  unfold phaseSign disagree
  rw [symp_right]
  by_cases hx : symp p x = 0 <;> by_cases hy : symp p y = 0
  · simp [hx,hy]
  · simp [hx,hy]
  · simp [hx,hy]
  · rw [bit_nonzero hx,bit_nonzero hy,show (1:Bit)+1 = 0 by decide]
    norm_num

/-- Entry of a Bell-basis matrix after averaging the bilateral Pauli
characters. Both off-diagonal logical labels and reference entries may
be arbitrary before the average. -/
theorem dephase (ρ : Matrix (Label k × R) (Label k × R) ℂ)
    (x y : Label k) (r s : R) :
    (∑ p : Label k, ((phaseSign p x:ℂ)*(phaseSign p y:ℂ))*ρ (x,r) (y,s)) /
      Fintype.card (Label k) =
      if x = y then ρ (x,r) (y,s) else 0 := by
  have h0 : x+y = 0 ↔ x = y := by
    constructor
    · intro h
      rw [← add_zero x,← double_zero y,← add_assoc,h,zero_add]
    · exact fun h => by rw [h,double_zero]
  have he : ((∑ p : Label k, phaseSign p (x+y))/(Fintype.card (Label k):ℝ)) =
      if x = y then 1 else 0 := by
    simpa only [phaseSign,h0] using average_sign (x+y)
  simp only [← Complex.ofReal_mul,character_product,← Finset.sum_mul,← Complex.ofReal_sum]
  rw [mul_div_right_comm,← Complex.ofReal_natCast,← Complex.ofReal_div,he]
  split <;> simp

end Delivery
end UniversalDistillation
