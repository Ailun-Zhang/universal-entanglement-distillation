module

public import UniversalDistillation.PacketFrame

/-!
# A polylogarithmic learning frame

Put z = ⌈log₂ N⌉. Use length z³ for learning, z² for verification
packets, and at most ⌊z^(1/4)⌋ arms. Clipping affects finitely many input
lengths. Every fixed arm eventually enters.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Packet
open Finset Real Filter Online
open scoped Topology

open Delivery Memory

def level (N : ℕ) := max 1 ⌈logs N⌉₊
def slots (N : ℕ) := max 1 ⌊root4 (level N)⌋₊
def length (N : ℕ) := min (max 1 N) ((level N)^3)
def size (N : ℕ) := (level N)^2
def penalty (N : ℕ) := ⌈log ((length N:ℝ)^3)/log 2⌉₊

theorem level_large : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro m
  filter_upwards [logs_grow.eventually (eventually_ge_atTop (m:ℝ))] with N h
  exact le_max_of_le_right (Nat.cast_le.mp (h.trans (Nat.le_ceil _)))

theorem slots_large : Tendsto slots atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro m
  filter_upwards [(fourth_grows.comp level_large).eventually (eventually_ge_atTop (m:ℝ))]
    with N h
  exact le_max_of_le_right (Nat.le_floor h)

theorem level_bounds (N : ℕ) (hn : 1 ≤ logs N) :
    logs N ≤ (level N:ℝ) ∧ (level N:ℝ) ≤ 2*logs N := by
  have h := Nat.le_ceil (logs N)
  rw [level,Nat.cast_max,Nat.cast_one]
  refine ⟨h.trans (le_max_right _ _),max_le (by linarith) ?_⟩
  have hh := Nat.ceil_lt_add_one (zero_le_one.trans hn)
  linarith

theorem short_length : ∀ᶠ N : ℕ in atTop, (level N:ℝ)^3 ≤ √(N:ℝ) := by
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let c : ℝ := (4/log 2)^3
  have h := h0.const_mul c
  simp only [Function.comp_def,one_mul,add_zero,mul_zero] at h
  filter_upwards [h.eventually (eventually_lt_nhds zero_lt_one),
    logs_grow.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ)] with N ht hl hn
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hs : 0 < √(N:ℝ) := by positivity
  have he : log (N:ℝ) = 2*log (√(N:ℝ)) := by
    have hz := Real.log_pow (√(N:ℝ)) 2
    rw [Real.sq_sqrt hp.le] at hz
    norm_num at hz
    exact hz
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) (level_bounds N hl).2 3
  rw [← mul_div_assoc,div_lt_one hs] at ht
  refine hb.trans (le_trans (le_of_eq ?_) ht.le)
  unfold c logs
  rw [he]
  ring

theorem eventual_length :
    ∀ᶠ N : ℕ in atTop, length N = (level N)^3 ∧ ⌊√(N:ℝ)⌋₊ ≤ N/length N := by
  filter_upwards [short_length,eventually_gt_atTop (0:ℕ)] with N hs hn
  have hp : 0 < level N := le_max_left 1 _
  have he : (level N)^3 ≤ N := by
    have hn' : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hn
    have hr : √(N:ℝ) ≤ N := (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,by nlinarith⟩
    exact_mod_cast hs.trans hr
  have hl : length N = (level N)^3 :=
    min_eq_right (he.trans (le_max_right _ _))
  refine ⟨hl,?_⟩
  rw [hl,Nat.le_div_iff_mul_le (by positivity)]
  have hh := mul_le_mul (Nat.floor_le (Real.sqrt_nonneg (N:ℝ))) hs
    (by positivity) (Real.sqrt_nonneg _)
  exact_mod_cast hh.trans_eq (Real.mul_self_sqrt (by positivity))

theorem length_grows : Tendsto length atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ level_large
  filter_upwards [eventual_length] with N h
  change level N ≤ length N
  rw [h.1]
  exact Nat.le_self_pow (by decide) _

def schedule : Schedule where
  B := length
  positive N := lt_min (lt_max_of_lt_left Nat.one_pos)
    (pow_pos (show 0 < level N from le_max_left 1 _) _)
  fits N hN := (min_le_left _ _).trans (max_le hN le_rfl)
  grow := length_grows
  many := by
    have hs : Tendsto (fun n : ℕ => ⌊√(n:ℝ)⌋₊) atTop atTop := by
      apply tendsto_atTop.2
      intro m
      filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (m:ℝ))] with n h
      exact Nat.le_floor h
    exact tendsto_atTop_mono' atTop (eventual_length.mono fun _ h => h.2) hs
  small_log := by
    have h0 := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp level_large).pow 2
    have hh := h0.const_mul (log 2)
    simp only [Function.comp_def,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N h
      exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr h)) (Nat.cast_nonneg _)
    filter_upwards [eventual_length,logs_grow.eventually (eventually_ge_atTop 1)] with N h hl
    have hp : 0 < (level N:ℝ) := Nat.cast_pos.mpr (show 0 < level N from le_max_left 1 _)
    have hb := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp (level_bounds N hl).1
    change log (N:ℝ)/(length N:ℝ) ≤ _
    rw [h.1,Nat.cast_pow]
    field_simp
    linarith only [hb]

theorem root_power (N : ℕ) : (root4 (level N))^4 = level N := by
  unfold root4
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

theorem slot_le {N : ℕ} (h : 1 ≤ root4 (level N)) : (slots N:ℝ) ≤ root4 (level N) := by
  rw [slots,Nat.cast_max,Nat.cast_one]
  exact max_le h (Nat.floor_le (zero_le_one.trans h))

theorem slot_budget : ∀ᶠ N in atTop, slots N ≤ breadth (schedule.m N) := by
  filter_upwards [eventual_length,logs_grow.eventually (eventually_ge_atTop 1),
    (fourth_grows.comp level_large).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop (0:ℕ)] with N hL hl hw hN
  have hw' : 2 ≤ root4 (level N) := hw
  have hk := slot_le (show 1 ≤ root4 (level N) by linarith)
  have h4 : 4*root4 (level N) ≤ level N := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hw' 3
    rw [← root_power N]
    nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ root4 (level N) by positivity),
      hw']
  have hm : √(N:ℝ) < (schedule.m N:ℝ)+1 := by
    refine (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr ?_) le_rfl)
    exact hL.2.trans (le_max_right _ _)
  have hs : log (N:ℝ) = 2*log (√(N:ℝ)) := by
    have he := Real.log_pow (√(N:ℝ)) 2
    rw [Real.sq_sqrt (by positivity)] at he
    norm_num at he
    exact he
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlog := Real.log_le_log (by positivity) hm.le
  have hz := (level_bounds N hl).2
  unfold logs at hz
  have hi := mul_le_mul_of_nonneg_right h4 hp.le
  have hi' := mul_le_mul_of_nonneg_right hk hp.le
  apply le_max_of_le_right
  apply Nat.le_floor
  rw [le_div_iff₀ hp]
  field_simp at hz
  linarith only [hs,hlog,hz,hi,hi']

def onlineLoss (N : ℕ) : ℝ :=
  let m := schedule.m N
  let A := (slots N:ℝ)*((slots N:ℝ)/explore m)
  (A*(scale m*log (slots N) + m/scale m) + A*√(2*m*log (m:ℝ)))/m

theorem online_zero : Tendsto onlineLoss atTop (𝓝 0) := by
  have h := charge_zero.comp schedule.m_grow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · refine Eventually.of_forall ?_
    intro N
    have hγ := (explore_range (schedule.m N)).1
    have hu : 0 < scale (schedule.m N) := by linarith only [scale_ge (schedule.m N)]
    have hj := Real.log_nonneg (show (1:ℝ) ≤ slots N from Nat.one_le_cast.mpr (le_max_left _ _))
    unfold onlineLoss
    dsimp only
    positivity
  filter_upwards [slot_budget] with N hJ
  let m := schedule.m N
  have hγ := (explore_range m).1
  have hu : 0 < scale m := by linarith only [scale_ge m]
  have hj : 1 ≤ (slots N:ℝ) := Nat.one_le_cast.mpr (le_max_left _ _)
  have hj' : (slots N:ℝ) ≤ breadth m := Nat.cast_le.mpr hJ
  have ha : (slots N:ℝ)*(slots N/explore m) ≤ amplitude m :=
    mul_le_mul hj' (div_le_div_of_nonneg_right hj' hγ.le) (by positivity) (by positivity)
  have hl := Real.log_le_log (zero_lt_one.trans_le hj) hj'
  have hb : 0 ≤ amplitude m := by unfold amplitude; positivity
  have h0 := Real.log_nonneg hj
  unfold onlineLoss
  dsimp only [Function.comp_def,charge]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul ha (add_le_add (mul_le_mul_of_nonneg_left hl hu.le) le_rfl)
    (add_nonneg (mul_nonneg hu.le h0) (div_nonneg (Nat.cast_nonneg _) hu.le)) hb)
    (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))

end Packet
end UniversalDistillation
