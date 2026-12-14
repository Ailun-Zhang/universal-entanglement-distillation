module

public import UniversalDistillation.Trigger

/-!
# Conditional cancellation on the enabled frames

The decision to activate the menu can be correlated with the source.
It is fixed on each past-history cell before the arm draw. The selected
arm probability cancels separately on those cells.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Delivery
variable {D : Design} {T : Run D} (S : Switch T)

private theorem cancel (T : Run D) (t : ℕ) (i : Fin T.n) (j : Fin D.J)
    (f : Fin T.n → ℝ) :
    (∑ w, fiber T.μ (T.hist t) i w *
      (inverseWeight D (T.pred t (T.hist t w)) (T.chosen t w) j * f w)) =
      (∑ w, (if T.chosen t w = j then fiber T.μ (T.hist t) i w else 0)*f w) /
        D.prob (T.pred t i) j := by
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases hw : T.hist t w = i
  · unfold inverseWeight
    rw [hw]
    split <;> ring
  · simp [fiber,hw]

private theorem centered (j : Fin D.J) (t : ℕ) (i : Fin T.n) :
    ∑ w, fiber T.μ (T.hist t) i w * S.residual j t w = 0 := by
  by_cases ht : t < D.m
  · have hm := cancel T t i j (fun _ => 1)
    have hp := (D.prob_bound (T.weights t ht i) j).1
    simp only [mul_one,T.mass t ht i j,mul_div_cancel_right₀ _ hp.ne'] at hm
    cases hi : S.active t i
    · apply sum_eq_zero
      intro w _
      by_cases hw : T.hist t w = i <;> simp [Switch.residual,Switch.on,fiber,hw,hi]
    · let p := fiber T.μ (T.hist t) i
      let c := fun w => inverseWeight D (T.pred t (T.hist t w)) (T.chosen t w) j
      have he (w) : p w * S.residual j t w = D.rate j*(p w - p w*c w) := by
        by_cases hw : T.hist t w = i
        · simp only [Switch.residual,Switch.on,Run.residual,c,hw,hi,ht,↓reduceIte]
          ring
        · simp [p,fiber,hw]
      change ∑ w, p w * S.residual j t w = 0
      simp only [he,← Finset.mul_sum,sum_sub_distrib]
      change ∑ w, p w*c w = ∑ w, p w at hm
      rw [hm,sub_self,mul_zero]
  · simp [Switch.residual,Run.residual,ht]

private theorem residual_bound (j : Fin D.J) (t : ℕ) (w : Fin T.n) :
    |S.residual j t w| ≤ D.A := by
  by_cases ht : t < D.m
  · have ht' := inverse_bounds (T.weights t ht (T.hist t w)) (T.chosen t w) j
    have hb : |1-inverseWeight D (T.pred t (T.hist t w)) (T.chosen t w) j| ≤ D.C :=
      abs_le.mpr ⟨by linarith only [ht'.2],by linarith only [ht'.1,D.C_ge]⟩
    rw [Switch.residual]
    split
    · rw [Run.residual,ite_eq_left ht,abs_mul,abs_of_nonneg (D.rate_bounds j).1]
      exact mul_le_mul (D.rate_bounds j).2 hb (abs_nonneg _) (Nat.cast_nonneg _)
    next => simpa using D.A_pos.le
  · simpa [Switch.residual,Run.residual,ht] using D.A_pos.le
theorem Switch.sampling_tail (j : Fin D.J) :
    (∑ w, if D.radius ≤ cumulative (S.residual j) D.m w then T.μ w else 0)
      ≤ 1/(D.m:ℝ) := by
  classical
  let y := fun (t : ℕ) (i : Fin T.n) =>
    if h : ∃ w, T.hist t w = i then cumulative (S.residual j) t h.choose else 0
  have law : History T.μ (S.residual j) T.hist y D.A := by
    refine ⟨T.nonneg,T.total,residual_bound S j,?_,centered S j⟩
    intro t w
    have h : ∃ v, T.hist t v = T.hist t w := ⟨w,rfl⟩
    unfold y
    rw [dite_eq_left h]
    apply sum_congr rfl
    intro s hs
    obtain ⟨hh,hc⟩ := T.past t w h.choose h.choose_spec.symm s (mem_range.mp hs)
    simp only [Switch.residual,Switch.on,Run.residual,hh,hc]
    rfl
  have hm : 1 ≤ (D.m:ℝ) := by exact_mod_cast D.frames
  have hr := azuma law D.frames D.A_pos (one_div_pos.mpr (zero_lt_one.trans_le hm))
    (div_le_self zero_le_one hm)
  rw [show 1/(1/(D.m:ℝ)) = D.m by simp] at hr
  exact hr


/-- The loss is charged only on histories where the menu is active. -/
theorem Switch.loss_mean (j : Fin D.J) (t : ℕ) (ht : t < D.m) :
    (∑ w, T.μ w * S.loss j t w) = ∑ i, S.gap j t i := by
  have hh := split_expectation T.μ (T.hist t) (fun _ => 1) (S.loss j t)
  simp only [one_mul] at hh
  rw [hh]
  apply sum_congr rfl
  intro i _
  cases hi : S.active t i
  · rw [Switch.gap,hi]
    simp only [Bool.false_eq_true,↓reduceIte]
    apply sum_eq_zero
    intro w _
    by_cases hw : T.hist t w = i <;> simp [Switch.loss,Switch.on,fiber,hw,hi]
  · have hp := (D.prob_bound (T.weights t ht i) j).1
    have h := cancel T t i j (fun w => D.rate j - (T.paid t w / D.B:ℝ))
    rw [T.deficit t ht i j,mul_div_cancel_left₀ _ hp.ne'] at h
    rw [Switch.gap,hi,ite_eq_left rfl]
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro w _
    by_cases hw : T.hist t w = i <;> simp [Switch.loss,Switch.on,Run.loss,fiber,hw,hi]

theorem Switch.loss_nonnegative (j : Fin D.J) (t : ℕ) (ht : t < D.m) (w : Fin T.n) :
    0 ≤ S.loss j t w := by
  rw [Switch.loss]
  split
  · exact T.nonnegative_loss j t ht w
  · exact le_rfl

theorem Switch.loss_tail (j : Fin D.J) {δ e : ℝ} (he : 0 < e)
    (hmean : ∀ t, t < D.m → (∑ i, S.gap j t i) ≤ δ) :
    (∑ w, if D.m*e ≤ cumulative (S.loss j) D.m w then T.μ w else 0) ≤ δ/e := by
  have hm : 0 < (D.m:ℝ) := by exact_mod_cast D.frames
  have hsum : (∑ w, T.μ w*cumulative (S.loss j) D.m w) ≤ D.m*δ := by
    simp only [cumulative,Finset.mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _t ∈ range D.m, δ := sum_le_sum fun t ht =>
        (S.loss_mean j t (mem_range.mp ht)).trans_le (hmean t (mem_range.mp ht))
      _ = _ := by simp
  rw [le_div_iff₀ he]
  apply (mul_le_mul_iff_right₀ hm).mp
  refine le_trans ?_ hsum
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro w _
  split
  next h => linarith only [mul_le_mul_of_nonneg_left h (T.nonneg w)]
  next =>
    simp only [zero_mul,mul_zero]
    exact mul_nonneg (T.nonneg w)
      (sum_nonneg (fun t ht => S.loss_nonnegative j t (mem_range.mp ht) w))

end Controller
end UniversalDistillation
