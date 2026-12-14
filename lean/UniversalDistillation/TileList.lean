module

public import UniversalDistillation.Hashing
public import UniversalDistillation.ListBudget
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting individual tile errors and charging false labels

The list consists of all words with at most h nonzero tile labels.
We identify its actual cardinality with the binomial volume and then
sum collision probabilities for one shared random symplectic shuffle.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter
open scoped Topology

open Budget Pauli Hashing

abbrev Pattern (b k : ℕ) := Fin b → Label k

def badCount {b k : ℕ} (x : Pattern b k) :=
  ∑ i, if x i = 0 then (0:ℕ) else 1

def ball (b k h : ℕ) : Finset (Pattern b k) :=
  univ.filter (fun x => badCount x ≤ h)

private theorem zero_count {b k : ℕ} (x : Pattern b k) : badCount x = 0 ↔ x = 0 := by
  constructor
  · intro he
    funext i
    have hh := single_le_sum (s := univ) (f := fun j => if x j = 0 then (0:ℕ) else 1)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold badCount at he
    rw [he] at hh
    by_contra h
    have h' : x i ≠ 0 := h
    simp [h'] at hh
  · rintro rfl
    simp [badCount]

private theorem volume_step (b k h : ℕ) : volume (b+1) k (h+1) =
    volume b k (h+1) + ((4:ℝ)^k-1)*volume b k h := by
  let A := (4:ℝ)^k-1
  unfold volume
  rw [sum_range_succ',sum_range_succ' (f := fun i => A^i * (b.choose i:ℝ)) h.succ]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul]
  rw [add_right_comm,Finset.mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.choose_succ_succ,Nat.cast_add]
  unfold A
  ring

private theorem ball_step (b k h : ℕ) :
    ((ball (b+1) k (h+1)).card:ℝ) =
    ((ball b k (h+1)).card:ℝ) + ((4:ℝ)^k-1)*((ball b k h).card:ℝ) := by
  let E := Fin.consEquiv (fun _ : Fin (b+1) => Label k)
  let f := fun x : Pattern (b+1) k => if badCount x ≤ h+1 then (1:ℝ) else 0
  have hcard : ((ball (b+1) k (h+1)).card:ℝ) = ∑ x, f x := by simp [ball,f]
  rw [hcard,← Equiv.sum_comp E f,Fintype.sum_prod_type]
  have hr (p : Label k) : (∑ x : Pattern b k, f (E (p,x))) =
      if p = 0 then ((ball b k (h+1)).card:ℝ) else ((ball b k h).card:ℝ) := by
    have he (x : Pattern b k) : badCount (E (p,x)) =
        (if p = 0 then 0 else 1)+badCount x := by
      change badCount (Fin.cons p x : Pattern (b+1) k) = _
      rw [badCount,Fin.sum_univ_succ]
      simp [badCount]
    unfold f
    simp only [he]
    by_cases hp : p = 0
    · simp only [hp,↓reduceIte,zero_add,sum_boole,ball]
    · simp only [hp,↓reduceIte,add_comm (1:ℕ),Nat.add_le_add_iff_right,sum_boole,ball]
  simp only [hr]
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Label k))]
  have he := sum_congr (s₁ := univ.erase (0 : Label k)) (s₂ := univ.erase (0 : Label k))
    (f := fun p => if p = 0 then ((ball b k (h+1)).card:ℝ) else ((ball b k h).card:ℝ))
    (g := fun _ => ((ball b k h).card:ℝ)) rfl (fun p hp => ite_eq_right (mem_erase.mp hp).1)
  rw [he,sum_const,card_erase_of_mem (mem_univ _),card_univ,Prefix.alphabet_size,nsmul_eq_mul,
    Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    pow_mul,show (2:ℝ)^2=4 by norm_num]
  simp

theorem ball_card (b k h : ℕ) : ((ball b k h).card:ℝ) = volume b k h := by
  induction b generalizing h with
  | zero =>
    have he : ball 0 k h = univ := by ext x; simp [ball,badCount]
    rw [he,volume,sum_range_succ']
    simp
  | succ b ih =>
    cases h with
    | zero =>
      have he : ball (b+1) k 0 = {0} := by ext x; simp [ball,zero_count]
      simp [he,volume]
    | succ h => rw [ball_step,ih,ih,volume_step]

/-- Any fixed packing of the tile labels into one logical label suffices. -/
def pack (b k : ℕ) : Pattern b k ≃ Label (b*k) := Fintype.equivOfCardEq (by
  unfold Pattern
  rw [Fintype.card_fun,Fintype.card_fin,Prefix.alphabet_size,Prefix.alphabet_size,← pow_mul]
  congr 1
  ring)

def conflict {b k : ℕ} (h s : ℕ) (x : Pattern b k) (U : Shuffle (b*k)) : Prop :=
  ∃ y ∈ ball b k h, x ≠ y ∧
    nullSyndrome s (U.perm (pack b k x) + U.perm (pack b k y))

instance {b k h s : ℕ} {x : Pattern b k} {U : Shuffle (b*k)} :
    Decidable (conflict h s x U) := by unfold conflict; infer_instance

theorem list_collision {b k s : ℕ} (h : ℕ) (x : Pattern b k)
    (hk : 0 < b*k) (hs : s ≤ b*k) :
    (∑ U : Shuffle (b*k), if conflict h s x U then (1:ℝ) else 0) /
      Fintype.card (Shuffle (b*k)) ≤ volume b k h * escape (b*k) s := by
  let p := pack b k
  let q := fun (y : Pattern b k) (U : Shuffle (b*k)) =>
    if x = y then (0:ℝ) else collision s (p x) (p y) U
  have hq (y : Pattern b k) (U : Shuffle (b*k)) : 0 ≤ q y U := by
    unfold q collision hit
    split_ifs <;> norm_num
  have hb (U : Shuffle (b*k)) :
      (if conflict h s x U then (1:ℝ) else 0) ≤ ∑ y ∈ ball b k h, q y U := by
    split
    next hc =>
      obtain ⟨y,hy,hxy,hu⟩ := hc
      have hh := single_le_sum (f := fun z => q z U) (fun z _ => hq z U) hy
      simpa [q,p,hxy,collision,hit,hu] using hh
    next => exact sum_nonneg (fun y _ => hq y U)
  have hp : (0:ℝ) < Fintype.card (Shuffle (b*k)) := by positivity
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun U _ => hb U)) hp.le) ?_
  rw [sum_comm,← ball_card,← nsmul_eq_mul,← sum_const,div_eq_mul_inv,Finset.sum_mul]
  apply sum_le_sum
  intro y _
  rw [← div_eq_mul_inv]
  by_cases hy : x = y
  · simp only [q,hy,↓reduceIte,sum_const_zero,zero_div]
    have hn {j : ℕ} : 0 ≤ (2:ℝ)^j-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    exact div_nonneg hn hn
  · simp only [q,hy,↓reduceIte]
    exact (collision_exact hk hs (p.injective.ne hy)).le

end Delivery
end UniversalDistillation
