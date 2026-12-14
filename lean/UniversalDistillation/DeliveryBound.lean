module

public import UniversalDistillation.Delivery

/-!
# A finite bound against every fixed expert

One martingale controls the importance sampling of a fixed cap. The
nonnegative shortfall from that cap is paid from its unconditional mean
by Markov's inequality. The conditional moments need never be stationary.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

variable {D : Design} (T : Run D)

private theorem centered (j : Fin D.J) (t : ℕ) (i : Fin T.n) :
    ∑ w, fiber T.μ (T.hist t) i w * T.residual j t w = 0 := by
  by_cases ht : t < D.m
  · let a := D.prob (T.pred t i) j
    have ha : 0 < a := (D.prob_bound (T.weights t ht i) j).1
    let p := fiber T.μ (T.hist t) i
    have he (w : Fin T.n) : p w * T.residual j t w =
        p w*D.rate j - (if T.chosen t w = j then p w else 0)*(D.rate j/a) := by
      by_cases hw : T.hist t w = i
      · unfold Run.residual inverseWeight
        simp only [ht,hw,↓reduceIte]
        unfold a
        split <;> ring
      · simp [p,fiber,hw]
    change (∑ w, p w*T.residual j t w) = 0
    simp only [he,sum_sub_distrib,← Finset.sum_mul]
    have hmass : (∑ w, if T.chosen t w = j then p w else 0) = (∑ w, p w)*a :=
      T.mass t ht i j
    rw [hmass]
    field_simp
    ring
  · simp [Run.residual,ht]

private theorem bounded_residual (j : Fin D.J) (t : ℕ) (w : Fin T.n) :
    |T.residual j t w| ≤ D.A := by
  by_cases ht : t < D.m
  · have ht' := inverse_bounds (T.weights t ht (T.hist t w)) (T.chosen t w) j
    have hb : |1-inverseWeight D (T.pred t (T.hist t w)) (T.chosen t w) j| ≤ D.C :=
      abs_le.mpr ⟨by linarith only [ht'.2],by linarith only [ht'.1,D.C_ge]⟩
    rw [Run.residual,ite_eq_left ht,abs_mul,abs_of_nonneg (D.rate_bounds j).1]
    exact mul_le_mul (D.rate_bounds j).2 hb (abs_nonneg _) (Nat.cast_nonneg _)
  · simpa [Run.residual,ht] using D.A_pos.le

theorem Run.sampling_tail (j : Fin D.J) :
    (∑ w, if D.radius ≤ cumulative (T.residual j) D.m w then T.μ w else 0)
      ≤ 1/(D.m:ℝ) := by
  classical
  let y := fun (t : ℕ) (i : Fin T.n) =>
    if h : ∃ w, T.hist t w = i then cumulative (T.residual j) t h.choose else 0
  have law : History T.μ (T.residual j) T.hist y D.A := by
    refine ⟨T.nonneg,T.total,bounded_residual T j,?_,centered T j⟩
    intro t w
    have h : ∃ v, T.hist t v = T.hist t w := ⟨w,rfl⟩
    unfold y
    rw [dite_eq_left h]
    apply sum_congr rfl
    intro s hs
    obtain ⟨hh,hc⟩ := T.past t w h.choose h.choose_spec.symm s (mem_range.mp hs)
    simp only [Run.residual,hh,hc]
  have hm : 1 ≤ (D.m:ℝ) := by exact_mod_cast D.frames
  have hr := azuma law D.frames D.A_pos (one_div_pos.mpr (zero_lt_one.trans_le hm))
    (div_le_self zero_le_one hm)
  rw [show 1/(1/(D.m:ℝ)) = D.m by simp] at hr
  exact hr

/-- The factor 1/a cancels on each history cell before any marginal
identity is applied. Thus feedback can change the conditional state. -/
theorem Run.loss_mean (j : Fin D.J) (t : ℕ) (ht : t < D.m) :
    (∑ w, T.μ w * T.loss j t w) = ∑ i, T.gap t i j := by
  have hh := split_expectation T.μ (T.hist t) (fun _ => 1) (T.loss j t)
  simp only [one_mul] at hh
  rw [hh]
  apply sum_congr rfl
  intro i _
  let p := fiber T.μ (T.hist t) i
  let a := D.prob (T.pred t i) j
  have ha : 0 < a := (D.prob_bound (T.weights t ht i) j).1
  have he (w : Fin T.n) : p w*T.loss j t w =
      ((if T.chosen t w = j then p w else 0)*(D.rate j - (T.paid t w/D.B:ℝ))) * a⁻¹ := by
    by_cases hw : T.hist t w = i
    · simp only [Run.loss,inverseWeight,hw,a]
      split <;> ring
    · simp [p,fiber,hw]
  change (∑ w, p w * T.loss j t w) = _
  simp only [he,← Finset.sum_mul]
  have hd : (∑ w, (if T.chosen t w = j then p w else 0)*
      (D.rate j - (T.paid t w/D.B:ℝ))) = a*T.gap t i j := T.deficit t ht i j
  rw [hd]
  field_simp

theorem Run.loss_tail (j : Fin D.J) {δ e : ℝ} (he : 0 < e)
    (hmean : ∀ t, t < D.m → (∑ i, T.gap t i j) ≤ δ) :
    (∑ w, if D.m*e ≤ cumulative (T.loss j) D.m w then T.μ w else 0) ≤ δ/e := by
  have hm : 0 < (D.m:ℝ) := by exact_mod_cast D.frames
  have hsum : (∑ w, T.μ w*cumulative (T.loss j) D.m w) ≤ D.m*δ := by
    simp only [cumulative,Finset.mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _t ∈ range D.m, δ := sum_le_sum fun t ht =>
        (T.loss_mean j t (mem_range.mp ht)).trans_le (hmean t (mem_range.mp ht))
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
      (sum_nonneg (fun t ht => T.nonnegative_loss j t (mem_range.mp ht) w))

/-- A definite lower bound on reported pairs per input site. -/
def Design.guarantee (D : Design) (N : ℕ) (e c : ℝ) :=
  ((D.m:ℝ)*D.B/N) * ((1-D.γ)*(c-e-D.cost))

private theorem good_delivery (j : Fin D.J) (w : Fin T.n) {N : ℕ} (hN : 0 < N)
    {e : ℝ} (hs : cumulative (T.residual j) D.m w ≤ D.radius)
    (he : cumulative (T.loss j) D.m w ≤ D.m*e) :
    D.guarantee N e (D.rate j) ≤ T.Y w / (N:ℝ) := by
  have hm : (0:ℝ) < D.m := by exact_mod_cast D.frames
  have hb : (0:ℝ) < D.B := by exact_mod_cast D.sites
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hid : cumulative (T.residual j) D.m w + cumulative (T.loss j) D.m w +
      (∑ t ∈ range D.m, T.x w t j) = D.m * D.rate j := by
    unfold cumulative
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _t ∈ range D.m, D.rate j := by
        apply sum_congr rfl
        intro t ht
        simp only [Run.residual,Run.loss,Run.x,feedback,mem_range.mp ht,↓reduceIte]
        ring
      _ = _ := by simp
  have hgain : (D.m:ℝ)*(D.rate j-e) - (D.regret + D.radius) ≤
      (∑ t ∈ range D.m, T.x w t j) - D.regret := by linarith only [hs,he,hid]
  have htot := (mul_le_mul_of_nonneg_left hgain (sub_nonneg.mpr D.limit)).trans (T.path_bound w j)
  rw [le_div_iff₀ hb] at htot
  unfold Design.guarantee Design.cost
  field_simp
  linarith only [htot]

/-- Every fixed comparator has a finite lower tail bound. Here δ is a
bound on its mean delivery deficit per site in each frame. -/
theorem Run.comparator (j : Fin D.J) {N : ℕ} (hN : 0 < N)
    {δ e R : ℝ} (he : 0 < e)
    (hmean : ∀ t, t < D.m → (∑ i, T.gap t i j) ≤ δ)
    (hr : R ≤ D.guarantee N e (D.rate j)) :
    T.short N R ≤ 1/(D.m:ℝ)+δ/e := by
  refine le_trans ?_ (add_le_add (T.sampling_tail j) (T.loss_tail j he hmean))
  rw [Run.short,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hp := T.nonneg w
  by_cases hs : D.radius ≤ cumulative (T.residual j) D.m w
  · rw [ite_eq_left hs]
    split_ifs <;> linarith
  rw [ite_eq_right hs,zero_add]
  by_cases hbad : D.m*e ≤ cumulative (T.loss j) D.m w
  · rw [ite_eq_left hbad]
    split <;> linarith
  have hy := hr.trans (good_delivery T j w hN (le_of_not_ge hs) (le_of_not_ge hbad))
  rw [le_div_iff₀' (by exact_mod_cast hN : (0:ℝ) < N)] at hy
  rw [ite_eq_right (not_lt_of_ge hy),ite_eq_right hbad]

end Delivery
end UniversalDistillation
