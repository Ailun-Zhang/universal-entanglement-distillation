module

public import UniversalDistillation.CleanFrame
public import UniversalDistillation.TriggeredBound

/-!
# Coordinating the learning, coding and verification scales

Take h = ⌈log₂ N⌉, L = max(56,4⌈√h⌉,hg), and B = min(N,max(1024,hL)).
The leading length count clips N=0 to a harmless sentinel. The packet
multiplier g can diverge arbitrarily slowly. Every estimate treats the
number of output pairs of a comparison expert as fixed.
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

def arms (N : ℕ) := 2*slots N
theorem arms_pos (N : ℕ) : 0 < arms N :=
  Nat.mul_pos (by decide) (show 0 < slots N from le_max_left 1 _)

variable (A : Growth)

def Growth.frame (N : ℕ) :=
  min (max 1 N) (max 1024 (level N*A.packet N))

theorem Growth.frame_pos (N : ℕ) : 0 < A.frame N :=
  lt_min (lt_max_of_lt_left Nat.one_pos) (lt_max_of_lt_left (by decide))

theorem Growth.stage :
    ∀ᶠ N in atTop, A.packet N = level N*A.g N ∧
      A.frame N = level N*A.packet N ∧ A.frame N ≤ length N ∧
      A.packet N ≤ Packet.size N ∧ level N ≤ A.frame N := by
  filter_upwards [A.eventual,eventual_length,level_large.eventually
    (eventually_ge_atTop 1024)] with N hp hl hh
  have hz : 0 < level N := by omega
  have h₁ : A.packet N ≤ Packet.size N := by
    rw [hp,Packet.size,sq]
    exact Nat.mul_le_mul_left _ (A.bounded _)
  have h₂ : level N*A.packet N ≤ length N := by
    rw [hl.1,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ h₁
  have h₃ : level N ≤ level N*A.packet N := Nat.le_mul_of_pos_right _ (A.packet_pos N)
  have h₄ : length N ≤ max 1 N := min_le_left _ _
  have hf : A.frame N = level N*A.packet N := by
    rw [Growth.frame,max_eq_right (hh.trans h₃),min_eq_right (h₂.trans h₄)]
  exact ⟨hp,hf,hf.symm ▸ h₂,h₁,h₃.trans hf.ge⟩

def Growth.schedule : Delivery.Schedule where
  B := A.frame
  positive := A.frame_pos
  fits N h := (min_le_left _ _).trans (max_le h le_rfl)
  grow := tendsto_atTop_mono' atTop (A.stage.mono (fun _ h => h.2.2.2.2)) level_large
  many := by
    refine tendsto_atTop_mono' atTop ?_ Packet.schedule.many
    filter_upwards [A.stage] with N h
    exact Nat.div_le_div_left h.2.2.1 (A.frame_pos N)
  small_log := by
    have h0 := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp level_large).const_mul
      (log 2)
    simp only [Function.comp_def,mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N h
      exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr h)) (Nat.cast_nonneg _)
    filter_upwards [A.stage,logs_grow.eventually (eventually_ge_atTop 1)] with N h hl
    have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
    have ht := (div_le_iff₀ hh).mp (level_bounds N hl).1
    have hz : 0 < (level N:ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (A.packet_pos N)
    have hc : (level N:ℝ) ≤ A.packet N :=
      Nat.cast_le.mpr (by rw [h.1]; exact Nat.le_mul_of_pos_right _ (A.positive N))
    change log (N:ℝ)/(A.frame N:ℝ) ≤ _
    rw [h.2.1,Nat.cast_mul]
    field_simp
    linarith only [ht,mul_le_mul_of_nonneg_right hc hh.le]

theorem Growth.m_eq {N : ℕ} (hN : 0 < N) : A.schedule.m N = N / A.frame N :=
  A.schedule.m_eq hN

theorem Growth.frame_short {N : ℕ} (hN : 0 < N) (ht : N ≤ 1024) :
    A.frame N = N ∧ A.schedule.m N = 1 := by
  have hb : A.frame N = N := by
    rw [Growth.frame,max_eq_right (show 1 ≤ N from hN)]
    exact min_eq_left (ht.trans (le_max_left _ _))
  exact ⟨hb,by rw [A.m_eq hN,hb,Nat.div_self hN]⟩

theorem Growth.arms_budget :
    ∀ᶠ N in atTop, arms N ≤ breadth (A.schedule.m N) := by
  filter_upwards [A.stage,eventual_length,logs_grow.eventually (eventually_ge_atTop 1),
    w_grows.eventually (eventually_ge_atTop 2),eventually_gt_atTop (0:ℕ)] with N hs hl hlog hw hn
  have hw' : 2 ≤ w N := hw
  have hk := Packet.slot_le (show 1 ≤ w N by linarith)
  have h4 : 8*w N ≤ level N := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hw' 3
    have he : w N^4 = level N := root_power N
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ w N by linarith),he]
  have hm : √(N:ℝ) < (A.schedule.m N:ℝ)+1 := by
    refine (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr ?_) le_rfl)
    rw [A.m_eq hn]
    exact hl.2.trans (Nat.div_le_div_left hs.2.2.1 (A.frame_pos N))
  have hp : log (N:ℝ) = 2*log (√(N:ℝ)) := by
    have he := Real.log_pow (√(N:ℝ)) 2
    rw [Real.sq_sqrt (by positivity)] at he
    norm_num at he
    exact he
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hu := Real.log_le_log (by positivity) hm.le
  have hz := (level_bounds N hlog).2
  unfold logs at hz
  have hi := mul_le_mul_of_nonneg_right h4 h2.le
  have hi' : (slots N:ℝ)*log 2 ≤ w N*log 2 := mul_le_mul_of_nonneg_right hk h2.le
  apply le_max_of_le_right
  apply Nat.le_floor
  rw [le_div_iff₀ h2,arms,Nat.cast_mul,Nat.cast_ofNat]
  field_simp at hz
  linarith only [hp,hu,hz,hi,hi']

end Controller
end UniversalDistillation
