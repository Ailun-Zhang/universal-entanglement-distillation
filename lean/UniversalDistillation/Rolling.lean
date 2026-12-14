module

public import UniversalDistillation.Hashing

/-!
# A rolling two-CNOT memory check

Before each data pair a fresh independent symplectic permutation mixes
the q memory pairs. Apply one CNOT from data to the first memory port
and another from the second port to data. Emit the data immediately.
An independent final mixing handles every nonzero comparison suffix.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Rolling
open Finset Real Filter
open scoped Topology

open Pauli Hashing
abbrev Data := Bit × Bit

structure Ports (q : ℕ) where
  first : Fin q
  second : Fin q
  distinct : first ≠ second

variable {q : ℕ} (P : Ports q)

/-- Data as control. The target X label acquires the control X and
the control Z acquires the target Z. -/
def write (d : Data) (m : Label q) : Data × Label q :=
  ((d.1, d.2+m.2 P.first),
    (fun i => m.1 i + if i = P.first then d.1 else 0, m.2))

/-- Memory as control. -/
def read (d : Data) (m : Label q) : Data × Label q :=
  ((d.1+m.1 P.second,d.2),
    (m.1,fun i => m.2 i + if i = P.second then d.2 else 0))

def step (d : Data) (m : Label q) := read P (write P d m).1 (write P d m).2
def next (d : Data) (m : Label q) := (step P d m).2
def emitted (d : Data) (m : Label q) := (step P d m).1

theorem emitted_eq (d : Data) (m : Label q) :
    emitted P d m = (d.1 + m.1 P.second,d.2 + m.2 P.first) := by
  simp [emitted,step,write,read,P.distinct.symm]

private theorem double (b : Bit) : b+b = 0 := by fin_cases b <;> decide

/-- For a fixed input datum the memory update is a bijection.
This includes the feedback shear from the first port to the second. -/
theorem next_involution (d : Data) (m : Label q) :
    next P d (next P d m) = m := by
  ext i <;> simp [next,step,read,write,P.distinct,add_assoc,double]

theorem inject_data (d : Data) : next P d 0 = 0 ↔ d = 0 := by
  constructor
  · intro h
    have h₁ := congrArg (fun x : Label q => x.1 P.first) h
    have h₂ := congrArg (fun x : Label q => x.2 P.second) h
    simp [next,step,read,write] at h₁ h₂
    exact Prod.ext h₁ h₂
  · rintro rfl
    ext i <;> simp [next,step,read,write]

private theorem target_iff (d : Data) (m t : Label q) :
    next P d m = t ↔ m = next P d t := by
  constructor
  · rintro rfl
    exact (next_involution P d m).symm
  · rintro rfl
    exact next_involution P d t

def price (q : ℕ) : ℝ := 1/((4:ℝ)^q-1)

theorem denominator (hq : 0 < q) : 0 < (4:ℝ)^q-1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) hq.ne')

def terminal (t m : Label q) :=
  (∑ S : Shuffle q, if S.perm m = t then (1:ℝ) else 0) / Fintype.card (Shuffle q)

theorem terminal_nonzero (hq : 0 < q) {m : Label q} (hm : m ≠ 0) (t : Label q) :
    terminal t m = if t = 0 then 0 else price q := by
  have he := uniform_difference hm (fun x => if x = t then (1:ℝ) else 0)
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num] at he
  simp only [sum_ite_eq',mem_univ,↓reduceIte] at he
  have hc : 0 < (Fintype.card (Shuffle q):ℝ) := by positivity
  have hp := denominator hq
  unfold terminal price
  by_cases ht : t = 0
  · rw [ite_eq_left ht]
    rw [ite_eq_left ht.symm,sub_self,mul_zero] at he
    rw [(mul_eq_zero.mp he).resolve_left hp.ne',zero_div]
  · rw [ite_eq_right ht]
    rw [ite_eq_right (Ne.symm ht),sub_zero,mul_one] at he
    rw [div_eq_div_iff hc.ne' hp.ne']
    linarith only [he]

theorem terminal_zero (m : Label q) :
    terminal 0 m = if m = 0 then 1 else 0 := by
  have h (S : Shuffle q) : S.perm m = 0 ↔ m = 0 := by
    rw [← fixed_zero S,S.perm.injective.eq_iff,fixed_zero S]
  have hc : 0 < (Fintype.card (Shuffle q):ℝ) := by positivity
  simp only [terminal,h,sum_const,card_univ,nsmul_eq_mul]
  split <;> simp [hc.ne']

/-- The function integrates over a new uniform seed at every step.
The target t is arbitrary but fixed independently of these seeds. -/
def chance (t : Label q) : List Data → Label q → ℝ
  | [], m => terminal t m
  | d :: ds, m =>
      (∑ S : Shuffle q, chance t ds (next P d (S.perm m))) / Fintype.card (Shuffle q)

def clean (ds : List Data) := ∀ d ∈ ds, d = 0

private theorem average_le {β : Type*} [Fintype β] [Nonempty β]
    (z : β → ℝ) {r : ℝ} (h : ∀ i, z i ≤ r) :
    (∑ i, z i) / Fintype.card β ≤ r := by
  rw [div_le_iff₀ (by positivity),mul_comm r]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

private theorem zero_suffix {ds : List Data} (hd : clean ds) (m : Label q) :
    chance P 0 ds m = if m = 0 then 1 else 0 := by
  induction ds generalizing m with
  | nil => exact terminal_zero m
  | cons d ds ih =>
    have htail : clean ds := fun x hx => hd x (List.mem_cons_of_mem _ hx)
    have hd0 : d = 0 := hd _ (List.mem_cons_self ..)
    subst d
    have h (S : Shuffle q) : next P 0 (S.perm m) = 0 ↔ m = 0 := by
      rw [target_iff,(inject_data P 0).mpr rfl,← fixed_zero S,S.perm.injective.eq_iff,fixed_zero S]
    have hc : 0 < (Fintype.card (Shuffle q):ℝ) := by positivity
    simp only [chance,ih htail,h,sum_const,card_univ,nsmul_eq_mul]
    split <;> simp [hc.ne']

private theorem nonzero_target {t : Label q} (ht : t ≠ 0) (ds : List Data) (m : Label q) :
    chance P t ds m ≤ price q := by
  have hq := (show 0 < q from (Nat.zero_le _).trans_lt P.first.isLt)
  induction ds generalizing m with
  | nil =>
    rw [chance]
    by_cases hm : m = 0
    · have hp := denominator hq
      simp [terminal,hm,fixed_zero,Ne.symm ht,price,hp.le]
    · rw [terminal_nonzero hq hm,ite_eq_right ht]
  | cons d ds ih =>
    rw [chance]
    exact average_le _ fun _ => ih _

/-- The zero target is controlled at the last nonzero datum. All later
memory transitions are invertible and fix zero. -/
private theorem zero_target (ds : List Data) (m : Label q) (h : m ≠ 0 ∨ ¬clean ds) :
    chance P 0 ds m ≤ price q := by
  classical
  have hq := (show 0 < q from (Nat.zero_le _).trans_lt P.first.isLt)
  have hp : 0 ≤ price q := (one_div_pos.mpr (denominator hq)).le
  induction ds generalizing m with
  | nil =>
    have hm : m ≠ 0 := h.resolve_right (by simp [clean])
    rw [chance,terminal_zero,ite_eq_right hm]
    exact hp
  | cons d ds ih =>
    rw [chance]
    by_cases htail : clean ds
    · simp only [zero_suffix P htail,target_iff P d]
      by_cases hm : m = 0
      · have hd : d ≠ 0 := by
          intro hd
          apply h.resolve_left (not_not.mpr hm)
          intro x hx
          rcases List.mem_cons.mp hx with hx | hx
          · exact hx.trans hd
          · exact htail _ hx
        have hv : 0 ≠ next P d 0 := Ne.symm (mt (inject_data P d).mp hd)
        simpa [hm,fixed_zero,hv] using hp
      · change terminal (next P d 0) m ≤ price q
        rw [terminal_nonzero hq hm]
        split
        · exact hp
        · exact le_rfl
    · exact average_le _ fun _ => ih _ (Or.inr htail)

/-- Every contaminated input, with any fixed suffix, has acceptance
probability at most 1/(4^q-1). -/
theorem rolling_bound (t : Label q) (ds : List Data) (m : Label q)
    (h : m ≠ 0 ∨ ¬clean ds) : chance P t ds m ≤ price q := by
  by_cases ht : t = 0
  · subst t
    exact zero_target P ds m h
  · exact nonzero_target P ht ds m

end Rolling
end UniversalDistillation
