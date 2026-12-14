module

public import UniversalDistillation.Pivot
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Controlled fanout and readout on the pivot

The two pivot sectors give a block matrix indexed by R ⊕ R. Taking z=1
or z=i chooses the X or Y observable. A list of local target gates shares
one pivot. The block calculation also applies to higher-dimensional
targets and an arbitrary spectator reference.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Pivot
open Finset Real Filter
open scoped Topology

open Matrix Pauli
variable {R : Type*} [Fintype R] [DecidableEq R]

def controlled (Q : Matrix R R ℂ) : Matrix (R ⊕ R) (R ⊕ R) ℂ :=
  fromBlocks 1 0 0 Q

def axis (z : ℂ) (Q : Matrix R R ℂ) : Matrix (R ⊕ R) (R ⊕ R) ℂ :=
  fromBlocks 0 (star z • Q) (z • Q) 0

theorem controlled_product (Q P : Matrix R R ℂ) :
    controlled Q * controlled P = controlled (Q*P) := by
  simp [controlled,fromBlocks_multiply]

theorem shared_pivot (L : List (Matrix R R ℂ)) :
    (L.map controlled).prod = controlled L.prod := by
  induction L with
  | nil => simp [controlled,fromBlocks_one]
  | cons Q L ih => simp only [List.map_cons,List.prod_cons,ih,controlled_product]

omit [Fintype R] in
theorem controlled_adjoint (Q : Matrix R R ℂ) :
    (controlled Q)ᴴ = controlled Qᴴ := by
  simp [controlled,fromBlocks_conjTranspose]

theorem controlled_unitary (Q : Matrix R R ℂ) (hu : Qᴴ * Q = 1) :
    (controlled Q)ᴴ * controlled Q = 1 := by
  rw [controlled_adjoint,controlled_product,hu,controlled,fromBlocks_one]

/-- Pulling back a pivot measurement through the fanout implements
the signed product observable. -/
theorem pullback (Q : Matrix R R ℂ) (hh : Qᴴ = Q) (z : ℂ) :
    (controlled Q)ᴴ * axis z 1 * controlled Q = axis z Q := by
  rw [controlled_adjoint,hh]
  simp [controlled,axis,fromBlocks_multiply]

/-- A readout comparison that is independently flipped at fixed rate f
in every round. -/
def constantReadout (f : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1/2) : Readout :=
  ⟨fun _ _ => f,fun _ _ => ⟨hf,hf'⟩⟩

def kept (F : Readout) : (s k : ℕ) → Label k → ℝ
  | 0, k, _ => if k = 0 then 0 else 1
  | _+1, 0, _ => 0
  | s+1, k+1, x =>
    (∑ r : Coin k, pass (parts x) (F.f k x) r * kept F s k (afterTest x r)) /
      Fintype.card (Coin k)

/-- Independent readout errors can reduce the yield even for a perfect
frame. The protection of the accepted output is a separate guarantee. -/
theorem ideal_kept (f : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1/2) (s k : ℕ) (hs : s < k) :
    kept (constantReadout f hf hf') s k 0 = (1-f)^s := by
  induction s generalizing k with
  | zero => simp [kept,hs.ne']
  | succ s ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h : s < k := Nat.lt_of_succ_lt_succ hs
      have he (r : Coin k) :
          pass (parts (0 : Label (k+1))) ((constantReadout f hf hf').f k 0) r = 1-f := by
        simp [pass,parts,mismatch,symp,constantReadout]
      rw [kept]
      simp only [after_ideal,ih k h,he,sum_const,card_univ,nsmul_eq_mul]
      have hp : (0:ℝ) < Fintype.card (Coin k) := by positivity
      rw [pow_succ,div_eq_iff hp.ne']
      ring

end Pivot
end UniversalDistillation
