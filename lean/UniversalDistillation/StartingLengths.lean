module

public import UniversalDistillation.ReceiverBudget

/-!
# Finite starting points without replacing the online rule

Here g=⌈√h⌉ and the risk exponent is two. The direct column counts
the clean, fully accepted target. The ordinary identity arm is evaluated
separately. No probability model for hardware faults is used.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Packet Memory

def standard : Growth where
  g N := ⌈√(level N:ℝ)⌉₊
  positive N := Nat.ceil_pos.mpr (by have hp : 0 < level N := le_max_left 1 _; positivity)
  bounded N := Nat.ceil_le.mpr (by
    have hp : (1:ℝ) ≤ level N := Nat.one_le_cast.mpr (le_max_left 1 _)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  unbounded := by
    have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp level_large)
    apply tendsto_atTop.2
    intro n
    filter_upwards [hs.eventually (eventually_ge_atTop (n:ℝ))] with N hn
    exact Nat.cast_le.mp (hn.trans (Nat.le_ceil _))

private theorem dyadic (n : ℕ) (hn : 1 ≤ n) : level (2^n) = n := by
  have h2 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [level,logs,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_cancel_right₀ _ h2]
  simpa using hn

private theorem ceil_four {n : ℕ} (h1 : 9 < n) (h2 : n ≤ 16) :
    ⌈√(n:ℝ)⌉₊ = 4 := by
  have he : ⌈√(n:ℝ)⌉₊ ≤ 4 := Nat.ceil_le.mpr
    (Real.sqrt_le_iff.mpr ⟨by positivity,by norm_num; exact h2⟩)
  have hh : ¬ ⌈√(n:ℝ)⌉₊ ≤ 3 := by
    rw [Nat.ceil_le,Real.sqrt_le_iff]
    norm_num
    exact h1
  omega

theorem level_1024 : level 1024 = 10 := by
  exact dyadic 10 (by decide)

theorem pilot_sizes : standard.packet 1024 = 56 ∧ groupCap 1024 = 16 ∧ arms 1024 = 2 := by
  have h4 := ceil_four (n := 10) (by decide) (by decide)
  have hk : slots 1024 = 1 := by
    have h : ⌊Delivery.root4 (level 1024)⌋₊ < 2 := by
      rw [Nat.floor_lt (by unfold Delivery.root4; positivity),level_1024]
      have he : √(10:ℝ) < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      unfold Delivery.root4
      push_cast
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
      exact he
    unfold slots
    omega
  have hs : standard.g 1024 = 4 := by change ⌈√(level 1024:ℝ)⌉₊ = 4; rw [level_1024,h4]
  have hc : groupCap 1024 = 16 := by rw [groupCap,level_1024,h4]
  exact ⟨by rw [Growth.packet,hc,hs,level_1024]; decide,hc,by rw [arms,hk]⟩

theorem pilot_checks : depth 56 = 6 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hu : depth 56 ≤ 6 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hp,← Real.log_pow]
    exact Real.log_le_log (by positivity) (by norm_num)
  have hl : ¬depth 56 ≤ 5 := by
    rw [depth,Nat.ceil_le]
    apply not_le.mpr
    rw [lt_div_iff₀ hp,← Real.log_pow]
    exact Real.log_lt_log (by positivity) (by norm_num)
  omega

theorem pilot_capacity :
    standard.fastCount 1024 = 15 ∧ standard.menuCount 1024 = 36 ∧
    standard.fastQ 2 1024 = 12 ∧ standard.menuQ 2 1024 = 13 ∧
    standard.directGoal 2 1024 = 480 := by
  obtain ⟨hb,hm⟩ := standard.frame_short (N := 1024) (by decide) le_rfl
  obtain ⟨hp,_,ha⟩ := pilot_sizes
  have hf : standard.fastCount 1024 = 15 := by rw [Growth.fastCount,hb,hp]
  have hg : standard.menuCount 1024 = 36 := by rw [Growth.menuCount,hb,hp,ha]
  have h1 : standard.fastQ 2 1024 = 12 := by
    rw [Growth.fastQ,hm,hf]
    exact exact_bank 2 1024 1 15 12 (by decide) (by norm_num) (by norm_num)
  have h2 : standard.menuQ 2 1024 = 13 := by
    rw [Growth.menuQ,hm,hg]
    exact exact_bank 2 1024 1 36 13 (by decide) (by norm_num) (by norm_num)
  exact ⟨hf,hg,h1,h2,by rw [Growth.directGoal,hf,hp,h1]⟩

/-- The first-match computation is exact on the ideal word, even with
ties. The conditional correctness of the chosen correction is separate. -/
theorem identity_1024 (c : Pauli.Label 16 → ℕ) (x : Pauli.Label 16)
    (U : Hashing.Shuffle 16) :
    let a := raw (cleanCost c x) (depth (standard.packet 1024)) x U
    (1024/16)*a = 576 ∧
    ((1024/16)*a/standard.packet 1024)*(standard.packet 1024-2*standard.menuQ 2 1024) = 300 := by
  obtain ⟨_,_,_,hq,_⟩ := pilot_capacity
  rw [pilot_sizes.1,pilot_checks,sixteen,hq]
  decide

theorem four_frames : standard.schedule.m 4096 = 4 := by
  have hl : level 4096 = 12 := dyadic 12 (by decide)
  have h4 := ceil_four (n := 12) (by decide) (by decide)
  have hg : standard.g 4096 = 4 := by change ⌈√(level 4096:ℝ)⌉₊ = 4; rw [hl,h4]
  rw [standard.m_eq (by decide),Growth.frame,Growth.packet,groupCap,hg,hl,h4]
  decide

end Controller
end UniversalDistillation
