module

public import UniversalDistillation.TriggeredMoments

/-!
# The finite comparator bound with a permanent trigger

The deterministic price of the initial direct mode is one frame plus
the difference between its per-site target and one. Only the average
nonnegative deficit on the enabled histories enters the probability bound.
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

def Switch.toll (N : ℕ) : ℝ := ((D.m:ℝ)*S.foregone+1)*D.B/N

private theorem good_delivery (j : Fin D.J) (hj : D.rate j ≤ 1)
    (w : Fin T.n) {N : ℕ} (hN : 0 < N)
    {e : ℝ} (hs : cumulative (S.residual j) D.m w ≤ D.radius)
    (he : cumulative (S.loss j) D.m w ≤ D.m*e) :
    D.guarantee N e (D.rate j)-S.toll N ≤ S.total w / (N:ℝ) := by
  have hm := Nat.cast_pos (α := ℝ) |>.mpr D.frames
  have hb := Nat.cast_pos (α := ℝ) |>.mpr D.sites
  have hN' := Nat.cast_pos (α := ℝ) |>.mpr hN
  have hid := S.credit_identity j w
  have hgain : (D.m:ℝ)*(D.rate j-e) - (D.regret + D.radius) ≤
      (∑ t ∈ range D.m, T.x w t j)+(∑ t ∈ range D.m, S.credit j w t) - D.regret := by
    linarith only [hs,he,hid]
  have hl := S.path_bound j hj w
  have htot := (sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left hgain
    (sub_nonneg.mpr D.limit)) le_rfl) le_rfl).trans hl
  rw [le_div_iff₀ hb] at htot
  unfold Design.guarantee Design.cost Switch.toll
  field_simp
  linarith only [htot]

/-- A finite unconditional statement valid at every positive length. -/
theorem Switch.comparator (j : Fin D.J) (hj : D.rate j ≤ 1) {N : ℕ} (hN : 0 < N)
    {δ e R : ℝ} (he : 0 < e)
    (hmean : ∀ t, t < D.m → (∑ i, S.gap j t i) ≤ δ)
    (hr : R ≤ D.guarantee N e (D.rate j)-S.toll N) :
    S.short N R ≤ 1/(D.m:ℝ)+δ/e := by
  refine le_trans ?_ (add_le_add (S.sampling_tail j) (S.loss_tail j he hmean))
  rw [Switch.short,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hp := T.nonneg w
  by_cases hs : D.radius ≤ cumulative (S.residual j) D.m w
  · rw [ite_eq_left hs]
    split_ifs <;> linarith
  rw [ite_eq_right hs,zero_add]
  by_cases hbad : D.m*e ≤ cumulative (S.loss j) D.m w
  · rw [ite_eq_left hbad]
    split
    · exact le_rfl
    · exact hp
  have hy := hr.trans (good_delivery S j hj w hN (le_of_not_ge hs) (le_of_not_ge hbad))
  rw [le_div_iff₀' (by exact_mod_cast hN : (0:ℝ) < N)] at hy
  rw [ite_eq_right (not_lt_of_ge hy),ite_eq_right hbad]

/-- The conditional nonnegative costs may be charged against a full
counterfactual distribution, even when activation and the current state
are correlated. -/
theorem Switch.omit_disabled (j : Fin D.J) (t : ℕ) (u : Fin T.n → ℝ)
    (hu : ∀ i, 0 ≤ u i)
    (he : ∀ i, S.active t i = true → T.gap t i j ≤ u i) :
    (∑ i, S.gap j t i) ≤ ∑ i, u i := by
  apply sum_le_sum
  intro i _
  rw [Switch.gap]
  split
  next hi => exact he i hi
  next => exact hu i

/-- A one-frame deployment is exactly its direct receiver. -/
theorem Switch.single (hm : D.m = 1) (w : Fin T.n) :
    S.total w = S.direct 0 w := by
  rw [Switch.total,hm,sum_range_one,Switch.delivered,Switch.on,S.start]
  rfl

end Controller
end UniversalDistillation
