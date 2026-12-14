module

public import UniversalDistillation.PacketRate

/-!
# Counting complete packets and active storage

Only complete packets consume verification checks. There are at most
NK/B of these across the run, with K the maximum number of candidate
pairs per site. The packet register can therefore use the smaller of the
two stated verifier budgets.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Packet
open Finset Real Filter Online
open scoped Topology

open Delivery Memory Rolling

def register (β : ℝ) (N : ℕ) :=
  max 2 ⌈log (1+(N:ℝ)^(β+1)*slots N/size N)/log 4⌉₊

theorem size_pos (N : ℕ) : 0 < size N :=
  pow_pos (show 0 < level N from le_max_left 1 _) _

theorem slots_le_size (N : ℕ) : slots N ≤ size N := by
  have hp : (1:ℝ) ≤ level N := Nat.one_le_cast.mpr (le_max_left 1 _)
  have h1 : √(level N:ℝ) ≤ level N := (Real.sqrt_le_iff).mpr
    ⟨Nat.cast_nonneg _, by nlinarith⟩
  have h2 : root4 (level N) ≤ level N := (Real.sqrt_le_iff).mpr
    ⟨Nat.cast_nonneg _,by nlinarith⟩
  have h3 : slots N ≤ level N :=
    max_le (le_max_left 1 _) (Nat.floor_le_of_le h2)
  exact h3.trans (Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) _)

theorem register_le (β : ℝ) (N : ℕ) : register β N ≤ needed β N := by
  apply max_le_max le_rfl
  apply Nat.ceil_mono
  have h4 := Real.log_pos (by norm_num : (1:ℝ)<4)
  apply div_le_div_of_nonneg_right _ h4.le
  apply Real.log_le_log (by positivity)
  rw [add_comm (1:ℝ)]
  refine add_le_add ?_ le_rfl
  rw [div_le_iff₀ (Nat.cast_pos.mpr (size_pos N))]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (slots_le_size N)) (by positivity)

theorem capacity_of_register (β : ℝ) {N m : ℕ} (hn : 0 < N)
    (hm : m * size N ≤ N * slots N) :
    m*price (register β N) ≤ budget β N := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<4)
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hs := Nat.cast_pos (α := ℝ) |>.mpr (size_pos N)
  have hp := Real.rpow_pos_of_pos hn' β
  have hq : 0 < register β N := (show 0 < 2 by decide).trans_le (le_max_left _ _)
  have hden := denominator hq
  have hu : 1+(N:ℝ)^(β+1)*slots N/size N ≤ 4^(register β N) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    exact (div_le_iff₀ hl).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hm' : (m:ℝ)*size N ≤ N*(slots N:ℝ) := by exact_mod_cast hm
  rw [Real.rpow_add hn',Real.rpow_one] at hu
  unfold price budget
  field_simp
  apply (mul_le_mul_iff_left₀ hs).mp
  field_simp at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hm' hp.le]

/-- The conservative workspace allowance includes a live code, two
groups, and one current pair in addition to the verification register.
It applies whenever the implementation obeys these finite workspace caps. -/
def workspace (β : ℝ) (N : ℕ) :=
  needed β N + 2*⌈√(level N:ℝ)⌉₊ + slots N + 1

theorem workspace_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => (workspace β N:ℝ)/logs N) atTop (𝓝 ((1+β)/2)) := by
  have hx := (w_grows.const_div_atTop 12)
  have hl := verifier_limit hβ
  have hu := hl.add hx
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [logs_grow.eventually (eventually_ge_atTop 0)] with N h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (by unfold workspace; omega)) h
  filter_upwards [logs_grow.eventually (eventually_ge_atTop 1),
    w_grows.eventually (eventually_ge_atTop 1)] with N hN hw
  have hp := zero_lt_one.trans_le hw
  have hlog := zero_lt_one.trans_le hN
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (level N:ℝ))
  have hs : w N^2 = √(level N:ℝ) := Real.sq_sqrt (by positivity)
  have he : w N^4 = (level N:ℝ) := root_power N
  have hj : (slots N:ℝ) ≤ w N := slot_le hw
  have hq : ((2:ℝ)*⌈√(level N:ℝ)⌉₊ + slots N + 1)*w N ≤ 6*(level N:ℝ) := by
    have hc' : (⌈√(level N:ℝ)⌉₊:ℝ) < w N^2+1 := by rw [hs]; exact hc
    have ha := pow_le_pow_right₀ hw (show (3:ℕ) ≤ 4 by omega)
    have hb := pow_le_pow_right₀ hw (show (2:ℕ) ≤ 4 by omega)
    have hd := le_self_pow₀ hw (show (4:ℕ) ≠ 0 by decide)
    linarith only [ha,hb,hd,he,mul_le_mul_of_nonneg_right hj hp.le,mul_lt_mul_of_pos_right hc' hp]
  have hv := (level_bounds N hN).2
  change (workspace β N:ℝ)/logs N ≤ (needed β N:ℝ)/logs N+12/w N
  unfold workspace
  push_cast
  field_simp
  linarith only [hq,hv]

end Packet
end UniversalDistillation
