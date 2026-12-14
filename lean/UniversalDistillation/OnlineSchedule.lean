module

public import UniversalDistillation.DeliveryBound

/-!
# Logarithmic menu and the online overhead

These estimates depend only on the frame count m. They apply to any
frame lengths with m tending to infinity.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

/-- Menus grow logarithmically. The protective maxima affect only small m. -/
def breadth (m : ℕ) : ℕ := max 1 ⌊log ((m:ℝ)+1) / log 2⌋₊
def root4 (m : ℕ) : ℝ := √(√(m:ℝ))
def denom (m : ℕ) : ℝ := ↑(max 1 ⌈root4 m⌉₊)
def scale (m : ℕ) : ℝ := ↑(max 2 ⌈√(m:ℝ)⌉₊)
def explore (m : ℕ) : ℝ := 1 / denom m
def amplitude (m : ℕ) : ℝ := breadth m * ((breadth m:ℝ)/explore m)
def charge (m : ℕ) : ℝ :=
  (amplitude m*(scale m * log (breadth m) + m / scale m) +
    amplitude m*√(2*m*log (m:ℝ))) / m

theorem widths_grow : Tendsto breadth atTop atTop := by
  have hl : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hl).atTop_div_const
    (Real.log_pos (by norm_num : (1:ℝ) < 2))
  apply tendsto_atTop.2
  intro n
  filter_upwards [hlog.eventually (eventually_ge_atTop (n:ℝ))] with m hm
  exact le_max_of_le_right (Nat.le_floor hm)

theorem fourth_grows : Tendsto root4 atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem explore_zero : Tendsto explore atTop (𝓝 0) := by
  have hd : Tendsto denom atTop atTop := by
    refine tendsto_atTop_mono ?_ fourth_grows
    intro m
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact tendsto_const_nhds.div_atTop hd

theorem explore_range (m : ℕ) : 0 < explore m ∧ explore m ≤ 1 := by
  have h : 1 ≤ denom m := Nat.one_le_cast.mpr (le_max_left _ _)
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le h),div_le_self zero_le_one h⟩

theorem scale_ge (m : ℕ) : 2 ≤ scale m := by
  unfold scale
  exact_mod_cast (le_max_left 2 ⌈√(m:ℝ)⌉₊)

private theorem fourth_power (m : ℕ) : (root4 m)^4 = (m:ℝ) := by
  unfold root4
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

private def factor : ℝ := 1+4/log 2

private theorem breadth_bound (m : ℕ) (h : 1 ≤ log (root4 m)) (hm : 0 < m) :
    (breadth m:ℝ) ≤ factor * log (root4 m) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ) := zero_lt_one.trans_le hm'
  have h1 : 1 ≤ factor := le_add_of_nonneg_right (by positivity)
  have h2 := Real.log_le_log (show 0 < (m:ℝ)+1 by positivity)
    (show (m:ℝ)+1 ≤ 2*m by linarith)
  rw [Real.log_mul (by norm_num) hpos.ne'] at h2
  have hlm : log (m:ℝ) = 4*log (root4 m) := by
    have ht := Real.log_pow (root4 m) 4
    rw [fourth_power] at ht
    norm_num at ht
    exact ht
  rw [hlm] at h2
  unfold breadth
  rw [Nat.cast_max,Nat.cast_one]
  apply max_le (one_le_mul_of_one_le_of_one_le h1 h)
  refine le_trans (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hl.le)) ?_
  unfold factor
  field_simp
  linarith only [h2,mul_le_mul_of_nonneg_left h hl.le]

private theorem sqrt_bound (m : ℕ) (hl : 1 ≤ log (root4 m)) :
    √(2*m*log (m:ℝ)) ≤ 3 * (root4 m)^2 * log (root4 m) := by
  let x := root4 m
  have h : (1:ℝ) ≤ log x := hl
  have h0 : 0 ≤ log x := zero_le_one.trans h
  have hx : x^4 = (m:ℝ) := fourth_power m
  have h1 : (8:ℝ)*log x ≤ 9*(log x)^2 := by nlinarith only [h]
  apply Real.sqrt_le_iff.mpr
  change 0 ≤ 3*x^2 * log x ∧ 2*m*log (m:ℝ) ≤ _
  refine ⟨by positivity,?_⟩
  rw [← hx,Real.log_pow]
  push_cast
  change _ ≤ (3*x^2 * log x)^2
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ x^4 by positivity)]

private theorem plate_bounds (m : ℕ) (hx : 1 ≤ root4 m) :
    denom m ≤ 2 * root4 m ∧ scale m ≤ 2*(root4 m)^2 ∧
      m / scale m ≤ (root4 m)^2 := by
  have he : (root4 m)^2 = √(m:ℝ) := Real.sq_sqrt (by positivity)
  have hh : 1 ≤ √(m:ℝ) := he ▸ one_le_pow₀ hx
  have h0 : 0 ≤ root4 m := zero_le_one.trans hx
  constructor
  · unfold denom
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) ((Nat.ceil_lt_add_one h0).le.trans (by linarith))
  constructor
  · unfold scale
    rw [he,Nat.cast_max,Nat.cast_ofNat]
    exact max_le (by linarith)
      ((Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith))
  · have h2 : √(m:ℝ) ≤ scale m :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [he,div_le_iff₀ (by linarith only [h2,hh])]
    exact le_trans (Real.mul_self_sqrt (show 0 ≤ (m:ℝ) by positivity)).ge
      (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

private theorem charge_estimate (m : ℕ) (hm : 0 < m)
    (hx : 1 ≤ root4 m) (hl : 1 ≤ log (root4 m)) :
    charge m ≤ (2*factor^2*(2*factor+4)) * (log (root4 m)^3 / root4 m) := by
  let x := root4 m
  let y := log x
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hyp : 0 < y := zero_lt_one.trans_le hl
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hfp : 0 < factor := add_pos zero_lt_one
    (div_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hJ : (breadth m:ℝ) ≤ factor*y := breadth_bound m hl hm
  have hJ1 : 1 ≤ (breadth m:ℝ) := Nat.one_le_cast.mpr (le_max_left _ _)
  have hj := Real.log_nonneg hJ1
  obtain ⟨hv,hu,hmu⟩ := plate_bounds m hx
  have ha : amplitude m ≤ (factor*y)*((factor*y)*(2*x)) := by
    unfold amplitude explore
    rw [one_div,div_inv_eq_mul]
    exact mul_le_mul hJ (mul_le_mul hJ hv (by unfold denom; positivity) (by positivity))
      (by unfold denom; positivity) (by positivity)
  have hc : scale m*log (breadth m) + m/scale m + √(2*m*log (m:ℝ)) ≤
      (2*x^2)*(factor*y) + x^2*y + 3*x^2*y := by
    have hlog := (Real.log_le_self (Nat.cast_nonneg (breadth m))).trans hJ
    exact add_le_add (add_le_add (mul_le_mul hu hlog hj (by positivity))
      (hmu.trans (le_mul_of_one_le_right (by positivity) hl))) (sqrt_bound m hl)
  have hu0 : 0 < scale m := by linarith only [scale_ge m]
  have h0 : 0 ≤ scale m*log (breadth m) + m/scale m + √(2*m*log (m:ℝ)) := by
    positivity
  unfold charge
  rw [← mul_add]
  refine (div_le_div_of_nonneg_right (mul_le_mul ha hc h0 (by positivity)) hm'.le).trans_eq ?_
  change _ / (m:ℝ) = (2*factor^2*(2*factor+4))*(y^3/x)
  rw [← fourth_power m]
  change _ / x^4 = _
  field_simp
  ring

/-- The complete deterministic regret and sampling charge per frame,
divided by the number of frames, tends to zero. -/
theorem charge_zero : Tendsto charge atTop (𝓝 0) := by
  have hx := fourth_grows
  have hlog := Real.tendsto_log_atTop.comp hx
  have hlim := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp hx).const_mul
    (2*factor^2*(2*factor+4))
  simp only [Function.comp_def,one_mul,add_zero,mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · refine Eventually.of_forall ?_
    intro m
    have hj := Real.log_nonneg (show (1:ℝ) ≤ breadth m from Nat.one_le_cast.mpr (le_max_left _ _))
    have hγ := (explore_range m).1
    have hu : 0 < scale m := by linarith only [scale_ge m]
    unfold charge amplitude
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ),hx.eventually (eventually_ge_atTop 1),
      hlog.eventually (eventually_ge_atTop 1)] with m hm h1 h2
    exact charge_estimate m hm h1 h2

end Delivery
end UniversalDistillation
