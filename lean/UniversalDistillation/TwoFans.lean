module

public import UniversalDistillation.CommutingPair
public import UniversalDistillation.PivotGates

/-!
# Rolling verification with a single terminal permutation

The binary update is the literal composition of two controlled-Pauli
fanouts and the two data-basis exchanges. The event bound averages
over fresh ordered commuting pairs at successive times and one terminal
mix. It holds for every fixed input and comparison word.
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

variable {q : ℕ}

def hadamard (z : Data × Label q) := ((z.1.2,z.1.1),z.2)

def twoFans (a : Pair q) (d : Data) (m : Label q) :=
  hadamard (Pivot.fanout a.r (hadamard (Pivot.fanout a.p (d,m))))

theorem actual_update (a : Pair q) (d : Data) (m : Label q) :
    (twoFans a d m).2 = advance a d m := by
  unfold twoFans hadamard Pivot.fanout advance controlledAdd
  simp only
  split_ifs <;> simp

theorem data_output (a : Pair q) (d : Data) (m : Label q) :
    (twoFans a d m).1 = (d.1+symp a.r m,d.2+symp a.p m) := by
  have h := (symmetric a.r a.p).trans a.commute
  by_cases hd : d.1 = 0 <;>
    simp [twoFans,hadamard,Pivot.fanout,hd,symp_right,h]

theorem clean_step (a : Pair q) : twoFans a 0 0 = 0 := by
  rw [Prod.ext_iff,data_output,actual_update]
  simp [symp,advance,controlledAdd]

def rolling (t : Label q) : List Data → Label q → ℝ
  | [], m => terminal t m
  | d :: ds, m =>
    (∑ a : Pair q, rolling t ds (advance a d m)) / Fintype.card (Pair q)

private theorem one_average [Nonempty (Pair q)] (f : Pair q → ℝ)
    (h : ∀ a, f a ≤ price q) :
    (∑ a, f a)/Fintype.card (Pair q) ≤ price q := by
  rw [div_le_iff₀ (by positivity),mul_comm (price q)]
  simpa using sum_le_sum (s := univ) (fun a _ => h a)

private theorem zero_tail [Nonempty (Pair q)] {ds : List Data} (hc : clean ds) (m : Label q) :
    rolling 0 ds m = if m = 0 then 1 else 0 := by
  induction ds generalizing m with
  | nil => exact terminal_zero m
  | cons d ds ih =>
    have hh : clean ds := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have hd := hc d (List.mem_cons_self ..)
    have hp : (0:ℝ) < Fintype.card (Pair q) := by positivity
    have he (a : Pair q) : advance a d m = 0 ↔ m = 0 := by
      rw [vanishing_iff,hd]
      simp [injected,controlledAdd,eq_comm]
    rw [rolling]
    simp only [ih hh,he,sum_const,card_univ,nsmul_eq_mul]
    split <;> simp [hp.ne']

private theorem last_zero [Nonempty (Pair q)] (hq : 2 ≤ q) (ds : List Data) (m : Label q)
    (h : m ≠ 0 ∨ ¬ clean ds) : rolling 0 ds m ≤ price q := by
  classical
  have hp : 0 ≤ price q := (one_div_pos.mpr (denominator (by omega))).le
  induction ds generalizing m with
  | nil =>
    have hm : m ≠ 0 := h.resolve_right (by simp [clean])
    rw [rolling,terminal_zero,ite_eq_right hm]
    exact hp
  | cons d ds ih =>
    rw [rolling]
    by_cases hh : clean ds
    · simp only [zero_tail hh,vanishing_iff]
      by_cases hd : d = 0
      · have hclean : clean (d::ds) := by
          intro z hz
          rcases List.mem_cons.mp hz with hz | hz
          · exact hz.trans hd
          · exact hh z hz
        have hm := h.resolve_right (not_not.mpr hclean)
        simpa [hd,injected,controlledAdd,Ne.symm hm] using hp
      · rw [injected_uniform hq hd]
        split
        · exact hp
        · exact le_rfl
    · exact one_average _ (fun _ => ih _ (Or.inr hh))

/-- Random commuting pairs suffice. An initial zero memory and entirely
zero data leave no residual data error, irrespective of the comparison
suffix. All other fixed words obey the bound below. -/
theorem two_fan_bound (hq : 2 ≤ q) (t : Label q) (ds : List Data) (m : Label q)
    (h : m ≠ 0 ∨ ¬ clean ds) : rolling t ds m ≤ price q := by
  let _ : Nonempty (Pair q) := exists_pair hq
  by_cases ht : t = 0
  · subst t
    exact last_zero hq ds m h
  clear h
  induction ds generalizing m with
  | nil =>
    rw [rolling]
    by_cases hm : m = 0
    · have hp : 0 ≤ price q := (one_div_pos.mpr (denominator (by omega))).le
      simpa [terminal,hm,fixed_zero,Ne.symm ht] using hp
    · rw [terminal_nonzero (by omega) hm,ite_eq_right ht]
  | cons d ds ih =>
    rw [rolling]
    exact one_average _ fun _ => ih _

theorem ideal_match (hq : 2 ≤ q) {ds : List Data} (h : clean ds) :
    rolling (0:Label q) ds 0 = 1 := by
  let _ : Nonempty (Pair q) := exists_pair hq
  simpa using zero_tail (q := q) h 0

end Rolling
end UniversalDistillation
