module

public import UniversalDistillation.OnlineSchedule
public import UniversalDistillation.Menu

/-!
# Frame schedules, integer verification charges and asymptotic coverage

Here m = ⌊N/B⌋ and s = ⌈log₂(m N²)⌉. The discarded remainder and
both verification and coding overheads are counted explicitly.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

/-- B can be changed on any finite set of lengths subject to the physical
frame-size bounds. The value at N=0 is an unused sentinel. -/
structure Schedule where
  B : ℕ → ℕ
  positive : ∀ N, 0 < B N
  fits : ∀ N, 0 < N → B N ≤ N
  grow : Tendsto B atTop atTop
  many : Tendsto (fun N => N/B N) atTop atTop
  small_log : Tendsto (fun N : ℕ => log (N:ℝ) / B N) atTop (𝓝 0)

def Schedule.m (F : Schedule) (N : ℕ) := max 1 (N/F.B N)
def Schedule.s (F : Schedule) (N : ℕ) := ⌈log ((F.m N:ℝ)*(N:ℝ)^2)/log 2⌉₊
def Schedule.η (F : Schedule) (N : ℕ) : ℝ := 1/2^(F.s N)
def Schedule.cover (F : Schedule) (N : ℕ) := ((F.m N:ℝ)*F.B N)/N

theorem Schedule.m_pos (F : Schedule) (N : ℕ) : 0 < F.m N := le_max_left 1 (N/F.B N)
theorem Schedule.m_grow (F : Schedule) : Tendsto F.m atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) F.many

theorem Schedule.m_eq (F : Schedule) {N : ℕ} (hN : 0 < N) : F.m N = N/F.B N := by
  exact max_eq_right ((Nat.le_div_iff_mul_le (F.positive N)).mpr
    (by simpa using F.fits N hN))

theorem Schedule.η_range (F : Schedule) (N : ℕ) : 0 < F.η N ∧ F.η N ≤ 1 :=
  ⟨by unfold Schedule.η; positivity,div_le_self zero_le_one (one_le_pow₀ (by norm_num))⟩

theorem Schedule.risk (F : Schedule) {N : ℕ} (hN : 0 < N) :
    (F.m N:ℝ)*F.η N ≤ 1/(N:ℝ)^2 := by
  have hm : 0 < (F.m N:ℝ) := Nat.cast_pos.mpr (F.m_pos N)
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hs : (F.m N:ℝ)*(N:ℝ)^2 ≤ 2^(F.s N) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  unfold Schedule.η
  field_simp
  linarith only [hs]

theorem Schedule.η_zero (F : Schedule) : Tendsto F.η atTop (𝓝 0) := by
  have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  simp only [div_pow,one_pow,zero_pow (by decide : 2 ≠ (0:ℕ))] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun N => (F.η_range N).1.le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact le_trans (le_mul_of_one_le_left (F.η_range N).1.le
    (Nat.one_le_cast.mpr (F.m_pos N))) (F.risk hN)

theorem Schedule.cover_one (F : Schedule) : Tendsto F.cover atTop (𝓝 1) := by
  have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp F.m_grow
  have hlo := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub h0
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hm : 0 < (F.m N:ℝ) := Nat.cast_pos.mpr (F.m_pos N)
    have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    have hb : (F.m N:ℝ)*F.B N ≤ N := by
      rw [F.m_eq hN]
      exact_mod_cast Nat.div_mul_le_self N (F.B N)
    have hh : (N:ℝ) < (F.m N:ℝ)*F.B N + F.B N := by
      rw [F.m_eq hN]
      exact_mod_cast Nat.lt_div_mul_add (F.positive N)
    change 1-1/(F.m N:ℝ) ≤ _
    unfold Schedule.cover
    field_simp
    linarith only [hb,mul_lt_mul_of_pos_left hh hm]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    unfold Schedule.cover
    rw [F.m_eq hN,div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast Nat.div_mul_le_self N (F.B N)

theorem Schedule.hash_zero (F : Schedule) :
    Tendsto (fun N => (F.s N:ℝ)/F.B N) atTop (𝓝 0) := by
  have h0 := (F.small_log.const_mul (3/log 2)).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp F.grow)
  simp only [mul_zero,add_zero,Function.comp_def] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hn : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hN
  have hm : 1 ≤ (F.m N:ℝ) := Nat.one_le_cast.mpr (F.m_pos N)
  have hnm : (F.m N:ℝ) ≤ N := by
    rw [F.m_eq hN]
    exact_mod_cast Nat.div_le_self N (F.B N)
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hb : 0 < (F.B N:ℝ) := Nat.cast_pos.mpr (F.positive N)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hm) hnm
  have h1 : 1 ≤ (F.m N:ℝ)*(N:ℝ)^2 := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hn)
  have hc := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h1) hl.le)
  change (F.s N:ℝ) < _ at hc
  rw [Real.log_mul (zero_lt_one.trans_le hm).ne' (by positivity),Real.log_pow] at hc
  push_cast at hc
  field_simp at hc ⊢
  linarith only [hc,hlog]

/-- Start with frames of at least B₀ sites whenever possible. At large
lengths the square-root rule takes over. -/
def size (B₀ N : ℕ) := min (max 1 N) (max (max 1 B₀) ⌊√(N:ℝ)⌋₊)

private theorem floor_sqrt_large : Tendsto (fun n : ℕ => ⌊√(n:ℝ)⌋₊) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (k:ℝ))] with n hn
  exact Nat.le_floor hn

private theorem sqrt_eventual (B₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, size B₀ N = ⌊√(N:ℝ)⌋₊ ∧
      1 ≤ ⌊√(N:ℝ)⌋₊ ∧ ⌊√(N:ℝ)⌋₊ * ⌊√(N:ℝ)⌋₊ ≤ N := by
  filter_upwards [floor_sqrt_large.eventually (eventually_ge_atTop (max 1 B₀))]
    with N h
  have h1 : 1 ≤ ⌊√(N:ℝ)⌋₊ := (le_max_left _ _).trans h
  have h2 : ⌊√(N:ℝ)⌋₊ * ⌊√(N:ℝ)⌋₊ ≤ N := by
    have hl := Nat.floor_le (Real.sqrt_nonneg (N:ℝ))
    have hh := (mul_self_le_mul_self (Nat.cast_nonneg _) hl).trans_eq (Real.mul_self_sqrt (by positivity))
    exact_mod_cast hh
  have h3 : ⌊√(N:ℝ)⌋₊ ≤ N := (Nat.le_mul_of_pos_right _ h1).trans h2
  exact ⟨by rw [size,max_eq_right h,min_eq_right (h3.trans (le_max_right _ _))],h1,h2⟩

def squareRoot (B₀ : ℕ) : Schedule where
  B := size B₀
  positive N := lt_min (lt_max_of_lt_left Nat.one_pos)
    (lt_max_of_lt_left (lt_max_of_lt_left Nat.one_pos))
  fits N hN := (min_le_left _ _).trans (max_le hN le_rfl)
  grow := by
    exact floor_sqrt_large.congr' (by
      filter_upwards [sqrt_eventual B₀] with N h
      exact h.1.symm)
  many := by
    refine tendsto_atTop_mono' atTop ?_ floor_sqrt_large
    filter_upwards [sqrt_eventual B₀] with N h
    change _ ≤ N/size B₀ N
    rw [h.1,Nat.le_div_iff_mul_le h.2.1]
    exact h.2.2
  small_log := by
    have h0 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 4
    simp only [one_mul,add_zero,pow_one,Function.comp_def,mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
      exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (Nat.cast_nonneg _)
    filter_upwards [sqrt_eventual B₀,eventually_gt_atTop (0:ℕ)] with N h hn
    change log (N:ℝ) / size B₀ N ≤ _
    rw [h.1]
    have hs : 1 ≤ (⌊√(N:ℝ)⌋₊:ℝ) := Nat.one_le_cast.mpr h.2.1
    have hs0 := zero_lt_one.trans_le hs
    have hl := Nat.floor_le (Real.sqrt_nonneg (N:ℝ))
    have hp := hs0.trans_le hl
    have hl2 := Real.log_nonneg (hs.trans hl)
    have hh : √(N:ℝ) ≤ 2*(⌊√(N:ℝ)⌋₊:ℝ) := by
      linarith only [Nat.lt_floor_add_one (√(N:ℝ)),hs]
    have h1 : log (N:ℝ) = 2*log (√(N:ℝ)) := by
      have he := Real.log_pow (√(N:ℝ)) 2
      rw [Real.sq_sqrt (by positivity)] at he
      norm_num at he
      exact he
    rw [h1]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh hl2]

end Delivery
end UniversalDistillation
