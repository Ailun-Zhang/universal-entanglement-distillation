module

public import UniversalDistillation.Hashing

/-!
# One pivot check with a product Pauli

The first qubit is measured along X or Y. Each other qubit receives a
uniform Pauli, including the identity. We work modulo Pauli phases.
The pivot can be any wire after a fixed relabelling.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Pivot
open Finset Real Filter
open scoped Topology

open Pauli Hashing

abbrev Coin (k : ℕ) := Bit × Label k
abbrev Split (k : ℕ) := (Bit × Bit) × Label k

variable {k : ℕ}

def parts (x : Label (k+1)) : Split k :=
  ((x.1 0,x.2 0), (fun i => x.1 i.succ,fun i => x.2 i.succ))

theorem parts_zero (x : Label (k+1)) : parts x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : x.1 0 = 0 := congrArg (fun z : Split k => z.1.1) h
    have h2 : x.2 0 = 0 := congrArg (fun z : Split k => z.1.2) h
    have h3 (i : Fin k) : x.1 i.succ = 0 := congrArg (fun z : Split k => z.2.1 i) h
    have h4 (i : Fin k) : x.2 i.succ = 0 := congrArg (fun z : Split k => z.2.2 i) h
    exact Prod.ext (funext (Fin.cases h1 h3)) (funext (Fin.cases h2 h4))
  · rintro rfl
    rfl

/-- Binary action of the controlled product Q on pivot and data. -/
def fanout (q : Label k) (x : Split k) : Split k :=
  ((x.1.1,x.1.2 + symp q x.2), if x.1.1 = 0 then x.2 else x.2 + q)

def pairing (x y : Split k) := x.1.1*y.1.2 + x.1.2*y.1.1 + symp x.2 y.2

def tested (r : Coin k) : Split k := ((1,r.1),r.2)
def mismatch (x : Split k) (r : Coin k) := x.1.2 + (r.1*x.1.1 + symp r.2 x.2)

private lemma twice (b : Bit) : b+b=0 := by fin_cases b <;> decide

theorem fanout_involution (q : Label k) (x : Split k) :
    fanout q (fanout q x) = x := by
  by_cases h : x.1.1 = 0 <;>
    simp [fanout,h,symp_right,alternating,add_assoc,twice,double_zero]
  rw [← h]

theorem fanout_symplectic (q : Label k) (x y : Split k) :
    pairing (fanout q x) (fanout q y) = pairing x y := by
  have cancel (a b c : Bit) : a+b+(c+b) = a+c := by
    rw [add_add_add_comm,twice,add_zero]
  have hx : x.1.1 = 0 ∨ x.1.1 = 1 := or_iff_not_imp_left.mpr bit_nonzero
  have hy : y.1.1 = 0 ∨ y.1.1 = 1 := or_iff_not_imp_left.mpr bit_nonzero
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [fanout,pairing,hx,hy,symp_add,symp_right,alternating,symmetric x.2 q]
  · exact cancel _ _ _
  · exact cancel _ _ _
  · rw [add_add_add_comm y.1.2 (symp q y.2) x.1.2 (symp q x.2),
      add_assoc (symp x.2 y.2) (symp q y.2) (symp q x.2)]
    exact cancel _ _ _

theorem measured_axis (r : Coin k) :
    fanout r.2 (tested r) = ((1,r.1),(0:Label k)) := by
  simp [tested,fanout,alternating,double_zero]

theorem mismatch_eq (x : Split k) (r : Coin k) :
    mismatch x r = pairing (fanout r.2 (tested r)) (fanout r.2 x) := by
  rw [fanout_symplectic]
  simp [mismatch,tested,pairing,add_assoc]

/-- f is the probability of a flip of the comparison bit. It is fixed
before the fresh coin is drawn and can depend on earlier outcomes. -/
def pass (x : Split k) (f : ℝ) (r : Coin k) : ℝ :=
  if mismatch x r = 0 then 1-f else f

private theorem paired (x : Split k) (f : ℝ) (b : Coin k)
    (hb : b.1*x.1.1 + symp b.2 x.2 = 1) (r : Coin k) :
    pass x f (r+b) = 1-pass x f r := by
  have hm : mismatch x (r+b) = mismatch x r + 1 := by
    simp only [mismatch,Prod.fst_add,Prod.snd_add,add_mul,symp_add]
    rw [← hb]
    ac_rfl
  unfold pass
  rw [hm]
  by_cases h : mismatch x r = 0
  · simp [h]
  · rw [bit_nonzero h,twice]
    simp

private theorem balanced (x : Split k) (f : ℝ) (b : Coin k)
    (hb : b.1*x.1.1 + symp b.2 x.2 = 1) :
    (∑ r, pass x f r)/Fintype.card (Coin k) = 1/2 := by
  have hr : (∑ r, pass x f (r+b)) = ∑ r, pass x f r :=
    Equiv.sum_comp (Equiv.addRight b) (pass x f)
  simp only [paired x f b hb,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hr
  rw [div_eq_iff (by positivity)]
  linarith only [hr]

/-- Every nonzero label passes with probability at most 1/2, including
an independent bit flip with probability at most 1/2. The exceptional
case is the pure Z error on the pivot, whose pass probability is f. -/
theorem one_check {x : Split k} (hx : x ≠ 0) {f : ℝ} (hf : f ≤ 1/2) :
    (∑ r, pass x f r)/Fintype.card (Coin k) ≤ 1/2 := by
  by_cases h : x.2 = 0
  · by_cases hp : x.1.1 = 0
    · have hq : x.1.2 ≠ 0 := fun hq => hx (Prod.ext (Prod.ext hp hq) h)
      have hc (r : Coin k) : pass x f r = f := by
        simp [pass,mismatch,hp,h,hq,symp]
      rw [div_le_iff₀ (by positivity)]
      simp only [hc,sum_const,card_univ,nsmul_eq_mul]
      rw [mul_comm _ f]
      exact mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)
    · exact (balanced x f (1,0) (by simp [bit_nonzero hp,symp])).le
  · obtain ⟨q,hq⟩ := nondegenerate h
    exact (balanced x f (0,q) (by simp [hq])).le

def afterTest (x : Label (k+1)) (r : Coin k) : Label k :=
  (fanout r.2 (parts x)).2

theorem after_ideal (r : Coin k) : afterTest 0 r = 0 := by
  simp [afterTest,fanout,parts]
  rfl

/-- Error probability of a comparison readout. The flip is independent
of the newly sampled X/Y and product Pauli. -/
structure Readout where
  f : ∀ k, Label (k+1) → ℝ
  valid : ∀ k x, 0 ≤ f k x ∧ f k x ≤ 1/2

def perfect : Readout := ⟨fun _ _ => 0,fun _ _ => ⟨le_rfl,by norm_num⟩⟩

/-- Probability of passing all remaining checks with a nonzero residual
label. Exhausting the register represents an abort. -/
def falseAccept (F : Readout) : (s k : ℕ) → Label k → ℝ
  | 0, _, x => if x = 0 then 0 else 1
  | _+1, 0, _ => 0
  | s+1, k+1, x =>
    (∑ r : Coin k, pass (parts x) (F.f k x) r * falseAccept F s k (afterTest x r)) /
      Fintype.card (Coin k)

theorem ideal_safe (F : Readout) (s k : ℕ) : falseAccept F s k 0 = 0 := by
  induction s generalizing k with
  | zero => simp [falseAccept]
  | succ s ih =>
    cases k with
    | zero => rfl
    | succ k => simp [falseAccept,after_ideal,ih]

/-- No union over labels or independence across frames is required.
Passing while remaining bad costs a factor of at most 1/2 at each step. -/
theorem sequential (F : Readout) (s k : ℕ) (x : Label k) :
    falseAccept F s k x ≤ 1/(2:ℝ)^s := by
  induction s generalizing k with
  | zero => simp [falseAccept]; split <;> norm_num
  | succ s ih =>
    cases k with
    | zero =>
      rw [falseAccept]
      positivity
    | succ k =>
      by_cases hx : x = 0
      · rw [hx,ideal_safe]
        positivity
      have h := one_check (mt (parts_zero x).mp hx) (F.valid k x).2
      have h1 (r : Coin k) : 0 ≤ pass (parts x) (F.f k x) r := by
        obtain ⟨h0,h2⟩ := F.valid k x
        unfold pass
        split <;> linarith
      have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ 1/(2:ℝ)^s by positivity)
      rw [div_mul_eq_mul_div,Finset.sum_mul] at h2
      rw [falseAccept]
      refine le_trans ?_ (h2.trans_eq ?_)
      · exact div_le_div_of_nonneg_right (sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (ih k (afterTest x r)) (h1 r)) (Nat.cast_nonneg _)
      · rw [pow_succ]
        field_simp

/-- The survival probability of an ideal label under independent
comparison flips at a fixed rate f. This affects yield. -/
theorem ideal_survival {f : ℝ} (hf1 : f ≤ 1) (s : ℕ) :
    1-(s:ℝ)*f ≤ (1-f)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hh := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hf1)
    rw [Nat.cast_succ,pow_succ]
    linarith only [hh,show 0 ≤ (s:ℝ)*f^2 by positivity]

/-- A subnormalized mixture of arbitrary pre-check labels and lengths. -/
structure Verification (s : ℕ) where
  n : ℕ
  μ : Fin n → ℝ
  size : Fin n → ℕ
  label : ∀ i, Label (size i)
  readout : Fin n → Readout
  nonnegative : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i ≤ 1

def Verification.risk {s : ℕ} (C : Verification s) :=
  ∑ i, C.μ i * falseAccept (C.readout i) s (C.size i) (C.label i)

theorem Verification.safe {s : ℕ} (C : Verification s) : C.risk ≤ 1/(2:ℝ)^s := by
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) C.mass)
  rw [Finset.sum_mul,Verification.risk]
  exact sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (sequential _ _ _ _) (C.nonnegative i))

end Pivot
end UniversalDistillation
