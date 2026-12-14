module

public import UniversalDistillation.FramePrice

/-!
# Sparse hidden marks after arbitrary feedback

Fix a complete observable history h and an arbitrary set I(h) of
overloaded segments. Conditional independence of the hidden marks is
unnecessary. Compare an unmarked word with each of its single flips.
For fixed I, the resulting events are disjoint.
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

abbrev Marks (D : Type*) := D → Bool

def flip (i : D) (z : Marks D) : Marks D := fun j => if j = i then !(z j) else z j

omit [Fintype D] in
private theorem flip_twice (i : D) (z : Marks D) : flip i (flip i z) = z := by
  funext j
  by_cases hj : j = i <;> simp [flip,hj]

private def toggle (i : D) : Equiv.Perm (Marks D) :=
  ⟨flip i,flip i,flip_twice i,flip_twice i⟩

def hit (I : Finset D) (z : Marks D) := ∃ i ∈ I, z i = true

instance (I : Finset D) (z : Marks D) : Decidable (hit I z) := by
  unfold hit
  infer_instance

/-- The mark comparison only needs an odds inequality at fixed other
marks. For instance, a prior odds lower bound p and a likelihood
comparison factor d give r = p/d. -/
def Odds (w : Marks D → ℝ) (r : ℝ) :=
  ∀ i z, z i = false → r*w z ≤ w (flip i z)

omit [Fintype D] in
private theorem unique_flip (I : Finset D) (z : Marks D) (v : ℝ) (hv : 0 ≤ v) :
    (∑ i ∈ I, if hit I (flip i z) then 0 else v) ≤ if hit I z then v else 0 := by
  split
  next h =>
    obtain ⟨j,hj,hz⟩ := h
    rw [sum_eq_single j]
    · split
      · exact hv
      · exact le_rfl
    · intro i _ hij
      have hh : hit I (flip i z) := ⟨j,hj,by simp [flip,Ne.symm hij,hz]⟩
      rw [ite_eq_left hh]
    · exact fun hx => (hx hj).elim
  next h =>
    apply le_of_eq
    apply sum_eq_zero
    intro i hi
    have hz : z i = false := Bool.eq_false_iff.mpr (fun he => h ⟨i,hi,he⟩)
    rw [ite_eq_left (show hit I (flip i z) from ⟨i,hi,by simp [flip,hz]⟩)]

theorem single_flip_bound (I : Finset D) (w : Marks D → ℝ)
    (hw : ∀ z, 0 ≤ w z) {r : ℝ} (ho : Odds w r) :
    I.card * (r*(∑ z, if hit I z then 0 else w z)) ≤ ∑ z, if hit I z then w z else 0 := by
  have h (i : D) (hi : i ∈ I) :
      r*(∑ z, if hit I z then 0 else w z) ≤
      ∑ z, if hit I (flip i z) then 0 else w z := by
    rw [← Equiv.sum_comp (toggle i) (fun z => if hit I (flip i z) then 0 else w z)]
    simp only [toggle,Equiv.coe_fn_mk,flip_twice,Finset.mul_sum]
    apply sum_le_sum
    intro z _
    split
    · rw [mul_zero]
    next he => exact ho i z (Bool.eq_false_iff.mpr (fun ht => he ⟨i,hi,ht⟩))
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,sum_comm] at hh
  exact hh.trans (sum_le_sum fun z _ => unique_flip I z (w z) (hw z))

def weight (w : H → Marks D → ℝ) (h : H) := ∑ z, w h z
def marked (w : H → Marks D → ℝ) (I : H → Finset D) (h : H) :=
  ∑ z, if hit (I h) z then w h z else 0

/-- Each overloaded, marked branch has all-pass probability at most
half. The error mass e includes all failures on that branch. -/
theorem expected_overload (w e : H → Marks D → ℝ) (I : H → Finset D)
    {r ε : ℝ} (hr : 0 < r)
    (hw : ∀ h z, 0 ≤ w h z) (he : ∀ h z, 0 ≤ e h z)
    (ho : ∀ h, Odds (w h) r)
    (bad : ∀ h z, hit (I h) z → w h z ≤ 2*e h z)
    (risk : (∑ h, ∑ z, e h z) ≤ ε) :
    (∑ h, (I h).card*weight w h) ≤ 2*ε*(Fintype.card D + 1/r) := by
  have hn (h : H) : 0 ≤ marked w I h := by
    unfold marked
    apply sum_nonneg
    intro z _
    split
    · exact hw h z
    · exact le_rfl
  have h1 (h : H) : (I h).card*weight w h ≤
      marked w I h*(Fintype.card D + 1/r) := by
    have h₁ := single_flip_bound (I h) (w h) (hw h) (ho h)
    have hs : weight w h - marked w I h = ∑ z, if hit (I h) z then 0 else w h z := by
      rw [weight,marked,← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      split <;> simp
    rw [← hs] at h₁
    have h₂ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_univ (I h)) : ((I h).card:ℝ) ≤ Fintype.card D) (hn h)
    change _ ≤ marked w I h at h₁
    field_simp
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hr.le]
  have h2 : ∑ h, marked w I h ≤ 2*ε := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left risk (by norm_num : (0:ℝ) ≤ 2))
    simp only [marked,Finset.mul_sum]
    apply sum_le_sum
    intro h _
    apply sum_le_sum
    intro z _
    split
    next hh => exact bad h z hh
    next => exact mul_nonneg (by norm_num) (he _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (Fintype.card D:ℝ) + 1/r by positivity))
  rw [Finset.sum_mul]
  exact sum_le_sum (fun h _ => h1 h)

end Memory
end UniversalDistillation
