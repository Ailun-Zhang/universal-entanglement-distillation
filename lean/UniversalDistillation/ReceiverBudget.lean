module

public import UniversalDistillation.ClockedFrames

/-!
# Verification budgets for two different packet counts

A direct arm removes the pilot before counting its possible packets.
A general arm can supply up to K candidates per site. Each arm spends
at most the same risk allowance, conditional on the preceding history.
The menu needs no extra union bound over the unchosen arms.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Memory Packet Delivery

def depth (L : ℕ) := ⌈log (L:ℝ)/log 2⌉₊

def bank (β : ℝ) (N m count : ℕ) :=
  max 2 ⌈log (1+(m:ℝ)*count*(N:ℝ)^β)/log 4⌉₊

theorem depth_power {L : ℕ} (hL : 0 < L) : (L:ℝ) ≤ 2^(depth L) := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp (Nat.le_ceil _)

theorem bank_power (β : ℝ) (N m count : ℕ) :
    1+(m:ℝ)*count*(N:ℝ)^β ≤ 4^(bank β N m count) := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<4))).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))

theorem bank_risk (β : ℝ) {N m : ℕ} (hn : 0 < N) (hm : 0 < m) (count : ℕ) :
    count * Rolling.price (bank β N m count) ≤ budget β N/m := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have he := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hp := Real.rpow_pos_of_pos hn' β
  have hq := Rolling.denominator
    (show 0 < bank β N m count from (show 0 < 2 by decide).trans_le (le_max_left _ _))
  unfold Rolling.price budget
  field_simp
  linarith only [bank_power β N m count]

theorem exact_bank (β : ℝ) (N m count q : ℕ) (hq : 2 < q)
    (hl : (4:ℝ)^(q-1) < 1+m*count*(N:ℝ)^β)
    (hu : 1+m*count*(N:ℝ)^β ≤ 4^q) : bank β N m count = q := by
  let x := log (1+m*count*(N:ℝ)^β)/log 4
  have h4 := Real.log_pos (by norm_num : (1:ℝ)<4)
  have h1 : ⌈x⌉₊ ≤ q := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ h4).mpr
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hu
  have h2 : ¬⌈x⌉₊ ≤ q-1 := by
    rw [Nat.ceil_le]
    apply not_le.mpr
    unfold x
    rw [lt_div_iff₀ h4,← Real.log_pow]
    exact Real.log_lt_log (by positivity) hl
  change max 2 ⌈x⌉₊ = q
  omega

variable (A : Growth)

def Growth.fastCount (N : ℕ) := (A.frame N-176)/A.packet N
def Growth.menuCount (N : ℕ) := A.frame N*arms N/A.packet N
def Growth.fastQ (β : ℝ) (N : ℕ) := bank β N (A.schedule.m N) (A.fastCount N)
def Growth.menuQ (β : ℝ) (N : ℕ) := bank β N (A.schedule.m N) (A.menuCount N)
def Growth.directGoal (β : ℝ) (N : ℕ) := A.fastCount N*(A.packet N-2*A.fastQ β N)

theorem Growth.ports_fit (N : ℕ) : arms N ≤ A.packet N := by
  have hz : 1 ≤ (level N:ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
  have hs : 1 ≤ √(level N:ℝ) := by simpa using Real.sqrt_le_sqrt hz
  have hw : root4 (level N) ≤ √(level N:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have he : slots N ≤ ⌈√(level N:ℝ)⌉₊ := max_le
    (Nat.one_le_cast.mp (hs.trans (Nat.le_ceil _)))
    (Nat.floor_le_of_le (hw.trans (Nat.le_ceil _)))
  have h1 : arms N ≤ groupCap N := by unfold arms groupCap; omega
  exact h1.trans ((le_max_right 56 _).trans (le_max_left _ _))

theorem Growth.reduced_counts {N : ℕ} (hn : 0 < N) :
    A.fastCount N ≤ A.menuCount N ∧ A.schedule.m N*A.menuCount N ≤ N := by
  have h1 : A.frame N -176 ≤ A.frame N*arms N :=
    (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ (arms_pos N))
  have h2 : A.menuCount N ≤ A.frame N := by
    have h3 := Nat.mul_le_mul_left (A.frame N) (A.ports_fit N)
    exact (Nat.div_le_div_right h3).trans_eq (Nat.mul_div_cancel _ (A.packet_pos N))
  refine ⟨Nat.div_le_div_right h1,(Nat.mul_le_mul_left _ h2).trans ?_⟩
  rw [A.m_eq hn]
  exact Nat.div_mul_le_self _ _

theorem Growth.register_bound (β : ℝ) {N : ℕ} (hn : 0 < N) :
    A.fastQ β N ≤ A.menuQ β N ∧ A.menuQ β N ≤ needed β N := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<4)
  obtain ⟨ha,hb⟩ := A.reduced_counts hn
  constructor
  · apply max_le_max le_rfl
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hl.le
    apply Real.log_le_log (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (Nat.cast_nonneg _)) (by positivity))
  · apply max_le_max le_rfl
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hl.le
    apply Real.log_le_log (by positivity)
    rw [Real.rpow_add (Nat.cast_pos.mpr hn),Real.rpow_one,add_comm (1:ℝ)]
    refine add_le_add ?_ le_rfl
    rw [mul_comm ((A.schedule.m N:ℝ)*A.menuCount N)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)

theorem Growth.goal_le (β : ℝ) (N : ℕ) : A.directGoal β N ≤ A.frame N :=
  ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
    (Nat.div_mul_le_self (A.frame N-176) (A.packet N))).trans (Nat.sub_le _ _)

end Controller
end UniversalDistillation
