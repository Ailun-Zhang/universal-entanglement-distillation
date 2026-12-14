module

public import UniversalDistillation.MarkovBridge

/-!
# The finite marked-segment tail

The mark comparison is valid for every word of the remaining marks.
Apply it successively to the unmarked mass on an observed set of costly
segments. This keeps the exact factor 1-(1-r)^t in the finite bound.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Memory
open Finset Real Filter Online
open scoped Topology

variable {D H : Type*} [Fintype D] [DecidableEq D] [Fintype H]

def avoid (w : Marks D → ℝ) (I : Finset D) :=
  ∑ z, if hit I z then 0 else w z

private theorem extend_avoid (w : Marks D → ℝ) {r : ℝ} (h1 : r ≤ 1)
    (hw : ∀ z, 0 ≤ w z) (ho : ConditionalMark w r) {i : D} {I : Finset D} (hi : i ∉ I) :
    avoid w (insert i I) ≤ (1-r)*avoid w I := by
  let g := fun z => if hit I z then (0:ℝ) else w z
  let f := fun z => if hit (insert i I) z then (0:ℝ) else w z
  have hle (z : Marks D) : f z ≤ g z := by
    unfold f g
    by_cases h : hit I z
    · obtain ⟨j,hj,hz⟩ := h
      have hh : hit (insert i I) z := ⟨j,mem_insert_of_mem hj,hz⟩
      rw [ite_eq_left hh]
      split
      · exact le_rfl
      · exact hw z
    · rw [ite_eq_right h]
      split
      · exact hw z
      · exact le_rfl
  have h (z : Marks D) : r*f z ≤ (1-r)*(g (flip i z)-f (flip i z)) := by
    by_cases hh : hit (insert i I) z
    · have h0 : f z = 0 := ite_eq_left hh
      rw [h0,mul_zero]
      exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (hle _))
    have hz : z i = false := Bool.eq_false_iff.mpr (fun ht => hh ⟨i,mem_insert_self _ _,ht⟩)
    have hflip : hit (insert i I) (flip i z) := ⟨i,mem_insert_self _ _,by simp [flip,hz]⟩
    have hi' : ¬hit I (flip i z) := by
      rintro ⟨j,hj,hj'⟩
      have hne : j ≠ i := fun he => hi (he ▸ hj)
      exact hh ⟨j,mem_insert_of_mem hj,by simpa [flip,hne] using hj'⟩
    unfold f g
    rw [ite_eq_right hh,ite_eq_right hi',ite_eq_left hflip,sub_zero]
    linarith only [ho i z hz]
  have he (z : Marks D) : flip i (flip i z) = z := by
    funext j
    by_cases hh : j = i <;> simp [flip,hh]
  let e : Equiv.Perm (Marks D) := ⟨flip i,flip i,he,he⟩
  have hf : (∑ z, f (flip i z)) = ∑ z, f z := Equiv.sum_comp e f
  have hg : (∑ z, g (flip i z)) = ∑ z, g z := Equiv.sum_comp e g
  have hs := sum_le_sum (s := univ) (fun z _ => h z)
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_sub_distrib,hf,hg] at hs
  change (∑ z, f z) ≤ (1-r)*∑ z, g z
  linarith only [hs]

theorem all_clear (w : Marks D → ℝ) (I : Finset D) {r : ℝ} (h1 : r ≤ 1)
    (hw : ∀ z, 0 ≤ w z) (ho : ConditionalMark w r) :
    avoid w I ≤ (1-r)^I.card * ∑ z, w z := by
  induction I using Finset.induction_on with
  | empty => simp [avoid,hit]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact (extend_avoid w h1 hw ho hi).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h1))

/-- The cap 2q is the part of each segment protected by the memory cut. -/
def required (m b q : ℕ) (T : ℝ) := ⌈(T-m*(2*(q:ℝ)))/b⌉₊

theorem marked_tail (w e : H → Marks D → ℝ) (Y : H → D → ℕ)
    {r T : ℝ} {b q : ℕ} (hr : 0 ≤ r) (h1 : r ≤ 1) (hb : 0 < b)
    (hw : ∀ h z, 0 ≤ w h z) (he : ∀ h z, 0 ≤ e h z)
    (ho : ∀ h, ConditionalMark (w h) r)
    (markedRank : ∀ h (z : Marks D) i, z i = true →
      Schmidt (2*q) (Y h i) (w h z-e h z) (e h z))
    (allRank : ∀ h z i, Schmidt (b+2*q) (Y h i) (w h z-e h z) (e h z)) :
    success w Y T/2 * (1-(1-r)^(required (Fintype.card D) b q T)) ≤ ∑ h, ∑ z, e h z := by
  let t := required (Fintype.card D) b q T
  have hr' := sub_nonneg.mpr h1
  have hg (h : H) : 0 ≤ weight w h := sum_nonneg (fun z _ => hw h z)
  have hpt (h : H) :
      (if T ≤ ∑ i, (Y h i:ℝ) then weight w h else 0)*(1-(1-r)^t) ≤ 2*∑ z, e h z := by
    split
    next hY =>
      by_cases hcap : ∀ i, Y h i ≤ b+2*q
      · have ht : t ≤ (overloaded q Y h).card := by
          apply Nat.ceil_le.mpr
          rw [div_le_iff₀' (Nat.cast_pos.mpr hb)]
          linarith only [hY,segment_cap Y h hcap]
        have ha : avoid (w h) (overloaded q Y h) ≤ (1-r)^t * weight w h :=
          (all_clear (w h) _ h1 (hw h) (ho h)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr' (sub_le_self _ hr) ht) (hg h))
        have hh : weight w h - avoid (w h) (overloaded q Y h) ≤ 2*∑ z, e h z := by
          rw [weight,avoid,← sum_sub_distrib,Finset.mul_sum]
          apply sum_le_sum
          intro z _
          split
          next hhit =>
            obtain ⟨i,hi,hz⟩ := hhit
            rw [sub_zero]
            exact half_barrier (markedRank h z i hz) (he h z) (mem_filter.mp hi).2
          next => rw [sub_self]; exact mul_nonneg (by norm_num) (he _ _)
        linarith only [ha,hh]
      · push Not at hcap
        obtain ⟨i,hi⟩ := hcap
        have hh := sum_le_sum (s := univ) (fun z _ =>
          half_barrier (allRank h z i) (he h z) hi)
        rw [← Finset.mul_sum] at hh
        exact le_trans (mul_le_of_le_one_right (hg h)
          (sub_le_self _ (pow_nonneg hr' t))) hh
    next =>
      rw [zero_mul]
      exact mul_nonneg (by norm_num) (sum_nonneg (fun z _ => he h z))
  have hh := sum_le_sum (s := univ) (fun h _ => hpt h)
  rw [← Finset.sum_mul,← Finset.mul_sum] at hh
  change success w Y T*(1-(1-r)^t) ≤ _ at hh
  change success w Y T / 2*(1-(1-r)^t) ≤ _
  linarith only [hh]

end Memory
end UniversalDistillation
