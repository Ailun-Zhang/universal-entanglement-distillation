module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Complex.Exponential

/-!
# Binary Pauli syndromes

The symplectic pairing models the disagreement bit in the logical Bell
basis. A translation by a single-coordinate witness exchanges its values.
This proof counts Pauli labels, including the identity. The physical
realization of a logical Bell label is an input to this calculation.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace UniversalDistillation
namespace Pauli
open Finset

abbrev Bit := ZMod 2
abbrev Label (k : ℕ) := (Fin k → Bit) × (Fin k → Bit)

def symp {k : ℕ} (p e : Label k) : Bit :=
  ∑ i, (p.1 i * e.2 i + p.2 i * e.1 i)

def disagree {k : ℕ} (p e : Label k) : ℝ :=
  if symp p e = 0 then 0 else 1

lemma bit_nonzero {x : Bit} (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | rfl | exact (h rfl).elim

lemma symp_add {k : ℕ} (p b e : Label k) :
    symp (p+b) e = symp p e + symp b e := by
  unfold symp
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul]
  ac_rfl

theorem nondegenerate {k : ℕ} {e : Label k} (he : e ≠ 0) :
    ∃ b, symp b e = 1 := by
  by_cases h : ∀ i, e.1 i = 0
  · have h' : ∃ i, e.2 i ≠ 0 := by
      by_contra! h'
      exact he (Prod.ext (funext h) (funext h'))
    obtain ⟨j,hj⟩ := h'
    refine ⟨(fun i => if i = j then 1 else 0,0),?_⟩
    simp [symp,ite_mul,bit_nonzero hj]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    refine ⟨(0,fun i => if i = j then 1 else 0),?_⟩
    simp [symp,ite_mul,bit_nonzero hj]

lemma flip {k : ℕ} (p b e : Label k) (h : symp b e = 1) :
    disagree (p+b) e = 1 - disagree p e := by
  unfold disagree
  rw [symp_add,h]
  by_cases hz : symp p e = 0
  · simp [hz]
  · rw [bit_nonzero hz,show (1:Bit)+1=0 by decide]
    simp

theorem average_disagreement {k : ℕ} (e : Label k) :
    (∑ p : Label k, disagree p e) / Fintype.card (Label k) =
      if e = 0 then 0 else 1/2 := by
  by_cases h : e = 0
  · simp [h,disagree,symp]
  rw [ite_eq_right h]
  obtain ⟨b,hb⟩ := nondegenerate h
  have hr : (∑ p : Label k, disagree (p+b) e) = ∑ p : Label k, disagree p e :=
    Equiv.sum_comp (Equiv.addRight b) (fun p => disagree p e)
  simp only [flip _ b e hb,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hr
  have hp : 0 < (Fintype.card (Label k) : ℝ) := by positivity
  rw [div_eq_iff hp.ne']
  linarith only [hr]

/-- Eigenvalue of the mean Pauli correlation in the logical Bell basis. -/
theorem average_sign {k : ℕ} (e : Label k) :
    (∑ p : Label k, (1 - 2 * disagree p e)) / Fintype.card (Label k) =
      if e = 0 then 1 else 0 := by
  have hp : 0 < (Fintype.card (Label k) : ℝ) := by positivity
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,
    sub_div,div_self hp.ne',mul_div_assoc,average_disagreement]
  split <;> norm_num

end Pauli
end UniversalDistillation
