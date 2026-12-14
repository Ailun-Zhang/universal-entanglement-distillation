module

public import UniversalDistillation.HiddenMarks
public import UniversalDistillation.Kraus

/-!
# The memory cut and a finite converse for sparse marks

Each branch after projecting the complementary outputs can be mixed.
The pure terms are given in at most 2^d product summands each, with
their squared norm accounted for by the Schmidt decomposition. The
pass event uses the entire reported Bell register.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Memory
open Finset Real Filter Online
open scoped Topology

open Phase

/-- A finite Schmidt decomposition across one Alice segment and the rest.
Here p is the joint all-pass mass and e the total error mass for that
branch. A product summand may have zero norm. -/
structure Schmidt (d y : ℕ) (p e : ℝ) where
  terms : ℕ
  A : Fin terms → Fin (2^d) → Fin (2^y) → ℂ
  B : Fin terms → Fin (2^d) → Fin (2^y) → ℂ
  hit : p = (∑ i, ‖∑ h, ∑ j, A i h j * B i h j‖^2) / 2^y
  norm : (∑ i, ∑ h, (∑ j, ‖A i h j‖^2)*(∑ j, ‖B i h j‖^2)) ≤ p+e

theorem schmidt_overlap {d y : ℕ} {p e : ℝ} (P : Schmidt d y p e) :
    (2:ℝ)^y*p ≤ 2^d*(p+e) := by
  have h := mul_le_mul_of_nonneg_left P.norm (show 0 ≤ (2:ℝ)^d by positivity)
  rw [Finset.mul_sum] at h
  have h0 := (eq_div_iff (by positivity : (2:ℝ)^y ≠ 0)).mp P.hit
  rw [mul_comm _ p,h0]
  refine le_trans (sum_le_sum ?_) h
  intro i _
  let v := fun h => ∑ j, P.A i h j * P.B i h j
  have ht : ‖∑ h, v h‖^2 ≤ (2:ℝ)^d * ∑ h, ‖v h‖^2 := by
    simpa using product_overlap (fun _ => 1) v
  exact ht.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun j _ => product_overlap (P.A i j) (P.B i j))) (by positivity))

theorem schmidt_cost {d y : ℕ} {p e : ℝ} (P : Schmidt d y p e) (he : 0 ≤ e) :
    ((2:ℝ)^(y-d)-1)*p ≤ e := by
  by_cases h : d ≤ y
  · have hh := schmidt_overlap P
    have heq : (2:ℝ)^y = 2^d * 2^(y-d) := by rw [← pow_add,Nat.add_sub_of_le h]
    rw [heq,mul_assoc,mul_le_mul_iff_right₀ (by positivity)] at hh
    linarith only [hh]
  · simpa [Nat.sub_eq_zero_of_le (le_of_not_ge h)] using he

/-- The half-success barrier for a branch with a deficient Schmidt rank. -/
theorem half_barrier {d y : ℕ} {w e : ℝ} (P : Schmidt d y (w-e) e)
    (he : 0 ≤ e) (hy : d < y) : w ≤ 2*e := by
  by_cases h : w ≤ e
  · linarith
  have h1 : (1:ℝ) ≤ 2^(y-d)-1 := by
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ y-d by omega)
    rw [pow_one] at hh
    linarith
  have ho := (le_mul_of_one_le_left (sub_nonneg.mpr (le_of_not_ge h)) h1).trans
    (schmidt_cost P he)
  linarith only [ho]

variable {D H : Type*} [Fintype D] [DecidableEq D] [Fintype H]

def overloaded (q : ℕ) (Y : H → D → ℕ) (h : H) :=
  univ.filter (fun i => 2*q < Y h i)

def success (w : H → Marks D → ℝ) (Y : H → D → ℕ) (t : ℝ) :=
  ∑ h, if t ≤ ∑ i, (Y h i:ℝ) then weight w h else 0

omit [DecidableEq D] [Fintype H] in
theorem segment_cap {b q : ℕ} (Y : H → D → ℕ) (h : H)
    (hy : ∀ i, Y h i ≤ b+2*q) :
    (∑ i, (Y h i:ℝ)) ≤ Fintype.card D *(2*(q:ℝ)) + b*((overloaded q Y h).card:ℝ) := by
  classical
  have hpt (i : D) : (Y h i:ℝ) ≤ 2*q + (if 2*q < Y h i then (b:ℝ) else 0) := by
    split
    · have hh := hy i
      exact_mod_cast (show Y h i ≤ 2*q+b by omega)
    next h₁ =>
      rw [add_zero]
      exact_mod_cast (le_of_not_gt h₁)
  have hs := sum_le_sum (s := univ) (fun i _ => hpt i)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,
    mul_comm _ (b:ℝ)] at hs
  exact hs

/-- The observable history h fixes the output lengths. For a marked
segment the cut has at most 2q qubits of cross-boundary Schmidt budget.
Every segment, marked or unmarked, has budget b+2q. -/
theorem finite_memory (w e : H → Marks D → ℝ) (Y : H → D → ℕ)
    {r ε t : ℝ} {b q : ℕ} (hr : 0 < r) (ht : 0 ≤ t)
    (hw : ∀ h z, 0 ≤ w h z) (he : ∀ h z, 0 ≤ e h z)
    (mass : (∑ h, weight w h) ≤ 1) (ho : ∀ h, Odds (w h) r)
    (markedRank : ∀ h (z : Marks D) i, z i = true → Schmidt (2*q) (Y h i) (w h z-e h z) (e h z))
    (allRank : ∀ h z i, Schmidt (b+2*q) (Y h i) (w h z-e h z) (e h z))
    (risk : (∑ h, ∑ z, e h z) ≤ ε) :
    t*(success w Y t-2*ε) ≤ Fintype.card D*(2*(q:ℝ)) +
      b*(2*ε*(Fintype.card D + 1/r)) := by
  have bad (h : H) (z : Marks D) (hh : hit (overloaded q Y h) z) : w h z ≤ 2*e h z := by
    obtain ⟨i,hi,hz⟩ := hh
    exact half_barrier (markedRank h z i hz) (he h z) (mem_filter.mp hi).2
  have ho' := expected_overload w e (overloaded q Y) hr hw he ho bad risk
  have hp (h : H) : 0 ≤ weight w h := sum_nonneg (fun z _ => hw h z)
  let c := (Fintype.card D:ℝ)*(2*(q:ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have hpt (h : H) :
      t*(if t ≤ ∑ i, (Y h i:ℝ) then weight w h else 0) ≤
      c*weight w h + b*((overloaded q Y h).card*weight w h) + (2*t)*(∑ z, e h z) := by
    have h1 := mul_nonneg hc (hp h)
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) b)
      (mul_nonneg (Nat.cast_nonneg _) (hp h) :
        0 ≤ ((overloaded q Y h).card:ℝ)*weight w h)
    have h3 : 0 ≤ ∑ z, e h z := sum_nonneg (fun z _ => he h z)
    by_cases hh : ∀ i, Y h i ≤ b+2*q
    · split
      next hyt =>
        have hy := mul_le_mul_of_nonneg_right (hyt.trans (segment_cap Y h hh)) (hp h)
        refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) h3))
        unfold c
        linarith only [hy]
      next => rw [mul_zero]; exact add_nonneg (add_nonneg h1 h2) (by positivity)
    · push Not at hh
      obtain ⟨i,hi⟩ := hh
      have hs := sum_le_sum (s := univ) (fun z _ => half_barrier (allRank h z i) (he h z) hi)
      rw [← Finset.mul_sum] at hs
      change weight w h ≤ _ at hs
      split
      · linarith only [h1,h2,mul_le_mul_of_nonneg_left hs ht]
      · rw [mul_zero]; exact add_nonneg (add_nonneg h1 h2) (by positivity)
  have hs := sum_le_sum (s := univ) (fun h _ => hpt h)
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at hs
  change t*success w Y t ≤ _ at hs
  have h4 := mul_le_of_le_one_right hc mass
  have h5 := mul_le_mul_of_nonneg_left ho' (Nat.cast_nonneg (α := ℝ) b)
  have h6 := mul_le_mul_of_nonneg_left risk (show 0 ≤ 2*t by positivity)
  change t*(success w Y t-2*ε) ≤ c + _
  linarith only [hs,h4,h5,h6]

end Memory
end UniversalDistillation
