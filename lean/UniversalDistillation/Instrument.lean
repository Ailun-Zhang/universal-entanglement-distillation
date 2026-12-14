module

public import UniversalDistillation.Kraus

/-!
# A finite product-Kraus converse and matching construction

Output length y has its own finite branch index type I y. The input is a
phase Bell word of K pairs. The contraction hypothesis only concerns those
normalized inputs. It follows from trace nonincrease of the instrument.
Aborted and discarded outputs need no branch in the positive-length sums.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset Pauli

structure Instrument (K : ℕ) (I : ℕ → Type*) where
  left : ∀ y, I y → Local K y
  right : ∀ y, I y → Local K y

variable {K : ℕ} {I : ℕ → Type*} [∀ y, Fintype (I y)]

def Instrument.pass (M : Instrument K I) (w : Word K) (y : ℕ) :=
  ∑ j, branchPass (M.left y j) (M.right y j) w

def Instrument.total (M : Instrument K I) (w : Word K) (y : ℕ) :=
  ∑ j, branchMass (M.left y j) (M.right y j) w

def Instrument.error (M : Instrument K I) (w : Word K) (y : ℕ) :=
  M.total w y - M.pass w y

def Instrument.subnormalized (M : Instrument K I) : Prop :=
  ∀ w, ∑ i ∈ range K, M.total w (i+1) ≤ 1

/-- Only the risk at the uniform phase mixture is needed. -/
def Instrument.risk (M : Instrument K I) (ε : ℝ) : Prop :=
  ∑ i ∈ range K, average M.error (i+1) ≤ ε

theorem Instrument.risk_of_pointwise (M : Instrument K I) {ε : ℝ}
    (hw : ∀ w, ∑ i ∈ range K, M.error w (i+1) ≤ ε) : M.risk ε :=
  averaged_risk hw

theorem Instrument.pass_nonnegative (M : Instrument K I) (w : Word K) (y : ℕ) :
    0 ≤ M.pass w y := sum_nonneg (fun _ _ => pass_nonneg _ _ _)

theorem Instrument.pass_bound (M : Instrument K I) (w : Word K) (y : ℕ) :
    M.pass w y ≤ M.total w y := sum_le_sum (fun _ _ => pass_le_mass _ _ _)

theorem Instrument.subprobability (M : Instrument K I) (hm : M.subnormalized) (w : Word K) :
    ∑ i ∈ range K, M.pass w (i+1) ≤ 1 :=
  le_trans (sum_le_sum (fun _ _ => M.pass_bound _ _)) (hm w)

/-- Exact-length separability bound for the uniform phase mixture derived
from the local matrix entries of the product-Kraus representation. -/
theorem Instrument.separable (M : Instrument K I) (y : ℕ) :
    ((2:ℝ)^y-1)*average M.pass y ≤ average M.error y := by
  have hb : (2:ℝ)^y * ∑ w, M.pass w y ≤ ∑ w, M.total w y := by
    unfold Instrument.pass Instrument.total
    rw [sum_comm,Finset.mul_sum,sum_comm (s := (univ : Finset (Word K)))
      (f := fun w j => branchMass (M.left y j) (M.right y j) w)]
    exact sum_le_sum (fun j _ => product_kraus _ _)
  unfold average Instrument.error
  rw [Finset.sum_sub_distrib,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hb]) (by positivity)

/-- The joint budget follows for every finite product-Kraus family under
the uniform-mixture risk cap. The distribution of unknown inputs is unrestricted. -/
theorem instrument_converse (M : Instrument K I) {ε : ℝ} (hr : M.risk ε) :
    ∑ i ∈ range K, (2:ℝ)^i*tail K (average M.pass) (i+1) ≤ ε :=
  joint_budget K (average M.pass) (average M.error) (fun y _ _ => M.separable y) hr

/-- One discounted table recovers the whole phase-word tail profile with
a multiplicative guarantee. The decoder's risk is bounded on every Pauli
input, even when the original risk assumption concerns only the uniform mixture. -/
theorem instrument_profile (M : Instrument K I) (hK : 0 < K)
    (hn : M.subnormalized) {ε : ℝ} (hr : M.risk ε) (hε : ε ≤ 1) :
    (∀ x : Label K, decoderRisk (rows (discount M.pass)) x ≤ ε) ∧
    ∀ (w : Word K) (r : ℕ), (1-ε)*toll r*tail K (M.pass w) r ≤
      earned (rows (discount M.pass)) (0,w) (Fin.cases 0 (atLeast K r)) := by
  have hg (w : Word K) (y : ℕ) (_ : 1 ≤ y) (_ : y ≤ K) := M.pass_nonnegative w y
  have hm := M.subprobability hn
  have hb := instrument_converse M hr
  exact ⟨(phase_profile hK M.pass hg hm hb).1,simultaneous_tail hK hε M.pass hg hm hb⟩

end Phase
end UniversalDistillation
