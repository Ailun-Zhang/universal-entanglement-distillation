module

public import UniversalDistillation.MemoryCut
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic memory scale

For α log₂ N sites per segment, exponentially small marking odds
c θ^b still suffice whenever 1 + β + α log₂ θ is positive. We account
for the incomplete last segment using the ceiling of N/b.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Memory
open Finset Real Filter Online
open scoped Topology

open Asymptotics

def logs (N : ℕ) := log (N:ℝ)/log 2
def width (α : ℝ) (N : ℕ) := ⌊α*logs N⌋₊
def segments (α : ℝ) (N : ℕ) := ⌈(N:ℝ)/width α N⌉₊
def cover (α : ℝ) (N : ℕ) := (segments α N:ℝ)*width α N/N
def exponent (α θ β : ℝ) := β + 1 + α*log θ/log 2

theorem logs_grow : Tendsto logs atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (Real.log_pos (by norm_num : (1:ℝ)<2))

theorem width_large {α : ℝ} (hα : 0 < α) : ∀ᶠ N in atTop, 0 < width α N := by
  filter_upwards [(logs_grow.const_mul_atTop hα).eventually (eventually_ge_atTop 1)] with N h
  exact Nat.floor_pos.mpr h

theorem width_limit {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N => (width α N:ℝ)/logs N) atTop (𝓝 α) := by
  have h := (tendsto_const_nhds (x := α) (f := atTop)).sub (logs_grow.const_div_atTop 1)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [logs_grow.eventually (eventually_gt_atTop 0)] with N hl
    have hx : α*logs N < (width α N:ℝ)+1 := Nat.lt_floor_add_one _
    change α-1/logs N ≤ _
    field_simp
    linarith only [hx]
  · filter_upwards [logs_grow.eventually (eventually_gt_atTop 0)] with N hl
    exact (div_le_iff₀ hl).mpr (Nat.floor_le (mul_nonneg hα.le hl.le))

private theorem width_sublinear {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ => (width α N:ℝ)/N) atTop (𝓝 0) := by
  have h0 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (α/log 2)
  simp only [one_mul,add_zero,pow_one,Function.comp_def,mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [logs_grow.eventually (eventually_gt_atTop 0)] with N hl
  have hx : (width α N:ℝ) ≤ α*logs N := Nat.floor_le (by positivity)
  refine (div_le_div_of_nonneg_right hx (Nat.cast_nonneg N)).trans_eq ?_
  unfold logs
  ring

theorem cover_limit {α : ℝ} (hα : 0 < α) : Tendsto (cover α) atTop (𝓝 1) := by
  have h1 := (width_sublinear hα).const_add 1
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [width_large hα,eventually_gt_atTop (0:ℕ)] with N hw hn
    rw [cover,one_le_div (Nat.cast_pos.mpr hn)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hw)).mp (Nat.le_ceil _)
  · filter_upwards [width_large hα,eventually_gt_atTop (0:ℕ)] with N hw hn
    have hp : 0 < (width α N:ℝ) := Nat.cast_pos.mpr hw
    have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
    have hx : (segments α N:ℝ) < (N:ℝ)/width α N + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    change cover α N ≤ 1+(width α N:ℝ)/N
    unfold cover
    field_simp at hx ⊢
    linarith only [hx]

private theorem exponent_lower {α θ β : ℝ} (hα : 0 < α) (hθ : 0 < θ) (h1 : θ ≤ 1)
    {N : ℕ} (hn : 1 < N) :
    (N:ℝ)^exponent α θ β ≤ (N:ℝ)^(β+1) * θ^(width α N) := by
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hn0 : 0 < (N:ℝ) := by positivity
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hx : (width α N:ℝ) ≤ α * (log (N:ℝ)/log 2) :=
    Nat.floor_le (mul_nonneg hα.le (div_nonneg (Real.log_pos hn').le hl.le))
  have he := mul_le_mul_of_nonpos_right hx (Real.log_nonpos hθ.le h1)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hn0,
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hn0,Real.log_pow]
  unfold exponent
  field_simp at he ⊢
  linarith only [he]

theorem marks_vanish {α θ β c : ℝ} (hα : 0 < α) (hθ : 0 < θ) (h1 : θ ≤ 1)
    (hc : 0 < c) (hex : 0 < exponent α θ β)
    (r : ℕ → ℝ) (hr : ∀ᶠ N in atTop, c*θ^(width α N) ≤ r N) :
    Tendsto (fun N : ℕ => (width α N:ℝ)/((N:ℝ)^(β+1)*r N)) atTop (𝓝 0) := by
  have h0 := ((isLittleO_log_rpow_atTop hex).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (α/(log 2*c))
  simp only [Function.comp_def,mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [hr] with N h
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) ((by positivity : 0 < c*θ^(width α N)).le.trans h))
  filter_upwards [hr,eventually_gt_atTop (1:ℕ)] with N h hn
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hw : (width α N:ℝ) ≤ α*(log (N:ℝ)/log 2) :=
    Nat.floor_le (mul_nonneg hα.le (div_nonneg (Real.log_pos hN).le hl.le))
  have hh : c*(N:ℝ)^exponent α θ β ≤ (N:ℝ)^(β+1)*r N := by
    have ht := mul_le_mul_of_nonneg_left (exponent_lower (β := β) hα hθ h1 hn) hc.le
    have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ (N:ℝ)^(β+1) by positivity)
    linarith only [ht,hs]
  have hp : 0 < c*(N:ℝ)^exponent α θ β := by positivity
  refine le_trans (div_le_div_of_nonneg_right hw (hp.le.trans hh)) ?_
  refine (div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans hw) hp hh).trans_eq ?_
  ring

end Memory
end UniversalDistillation
