module

public import UniversalDistillation.Commissioning

/-!
# Packets small enough to hold until the flag arrives

The positive integer multiplier g may grow arbitrarily slowly. Packet
length is h g with h = ⌈log₂ N⌉. The verifier uses the conservative
register for N portions. Active and pending qubits are both counted.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Packet Memory Delivery

structure Growth where
  g : ℕ → ℕ
  positive : ∀ N, 0 < g N
  bounded : ∀ N, g N ≤ level N
  unbounded : Tendsto g atTop atTop

variable (A : Growth)

def groupCap (N : ℕ) := 4*⌈√(level N:ℝ)⌉₊

def Growth.packet (N : ℕ) := max (max 56 (groupCap N)) (level N * A.g N)
def Growth.allowance (β : ℝ) (N : ℕ) := A.packet N + workspace β N + 6*⌈√(level N:ℝ)⌉₊

theorem Growth.packet_pos (N : ℕ) : 0 < A.packet N :=
  (Nat.mul_pos (le_max_left 1 _) (A.positive N)).trans_le (le_max_right _ _)

theorem Growth.eventual : ∀ᶠ N in atTop, A.packet N = level N*A.g N := by
  filter_upwards [level_large.eventually (eventually_ge_atTop 64)] with N h
  have hn : (64:ℝ) ≤ level N := by exact_mod_cast h
  have hs : √(level N:ℝ) ≤ (level N:ℝ)/8 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hn]⟩
  have he := Nat.ceil_lt_add_one (Real.sqrt_nonneg (level N:ℝ))
  have hx : groupCap N ≤ level N := by
    unfold groupCap
    exact_mod_cast (show (4:ℝ)*⌈√(level N:ℝ)⌉₊ ≤ level N by linarith only [hn,hs,he])
  exact max_eq_right ((max_le (by omega : 56 ≤ level N) hx).trans
    (Nat.le_mul_of_pos_right _ (A.positive N)))

theorem Growth.slot_le (N : ℕ) : slots N ≤ A.packet N := by
  have hl : 1 ≤ (level N:ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
  have hs : √(level N:ℝ) ≤ level N := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hw : root4 (level N) ≤ level N := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  exact (max_le (le_max_left 1 _) (Nat.floor_le_of_le hw)).trans
    ((Nat.le_mul_of_pos_right _ (A.positive N)).trans (le_max_right _ _))

theorem level_ratio : Tendsto (fun N => (level N:ℝ)/logs N) atTop (𝓝 1) := by
  have h1 := (logs_grow.const_div_atTop 1).const_add 1
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [logs_grow.eventually (eventually_ge_atTop 1)] with N h
    exact (one_le_div (zero_lt_one.trans_le h)).mpr (level_bounds N h).1
  filter_upwards [logs_grow.eventually (eventually_ge_atTop 1)] with N h
  have hp := zero_lt_one.trans_le h
  change (level N:ℝ)/logs N ≤ 1+1/logs N
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',one_mul,level,Nat.cast_max,Nat.cast_one]
  exact max_le (by linarith) (Nat.ceil_lt_add_one hp.le).le

/-- One waiting packet plus the entire active budget is asymptotic
to g log₂ N. This counts even overlapping registers conservatively. -/
theorem Growth.total_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => (A.allowance β N:ℝ)/(logs N*A.g N)) atTop (𝓝 1) := by
  have hs := ((workspace_limit hβ).const_mul 4).div_atTop
    (tendsto_natCast_atTop_atTop.comp A.unbounded)
  have h := level_ratio.add hs
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' level_ratio h ?_ ?_
  · filter_upwards [A.eventual,logs_grow.eventually (eventually_gt_atTop 0)] with N hn hl
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (A.positive N)
    rw [Growth.allowance,hn]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (show level N*A.g N ≤
        level N*A.g N+workspace β N+6*⌈√(level N:ℝ)⌉₊ by omega)) (mul_nonneg hl.le hp.le))
    rw [Nat.cast_mul,mul_div_mul_right _ _ hp.ne']
  · filter_upwards [A.eventual,logs_grow.eventually (eventually_gt_atTop 0)] with N hn hl
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (A.positive N)
    have hb : A.allowance β N ≤ level N*A.g N+4*workspace β N := by
      unfold Growth.allowance workspace
      rw [hn]
      omega
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (mul_nonneg hl.le hp.le)) ?_
    change _ ≤ (level N:ℝ)/logs N+4*((workspace β N:ℝ)/logs N)/A.g N
    push_cast
    field_simp
    linarith

def Growth.toll (β : ℝ) (N k : ℕ) :=
  1/(level N:ℝ) + 2*(β+3)*k/A.g N

theorem Growth.toll_zero (β : ℝ) (k : ℕ) :
    Tendsto (fun N => A.toll β N k) atTop (𝓝 0) := by
  have ht := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp level_large).add
    ((tendsto_natCast_atTop_atTop.comp A.unbounded).const_div_atTop (2*(β+3)*k))
  rw [add_zero] at ht
  exact ht

/-- The floor loss from the final incomplete packet and the memory
and closing pairs of every complete packet. -/
def Growth.reserve (β : ℝ) (N n : ℕ) :=
  A.packet N + (n/A.packet N)*(2*needed β N)

theorem Growth.reserve_bound {β : ℝ} (hβ : 0 < β) {N n k : ℕ}
    (hs : Sizes β N) (hsz : A.packet N = level N * A.g N) (hn : n ≤ length N*k) :
    (A.reserve β N n : ℝ)/length N ≤ A.toll β N k := by
  have hl := Nat.cast_pos (α := ℝ) |>.mpr (schedule.positive N)
  change 0 < (length N:ℝ) at hl
  have hz : 0 < (level N:ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (A.packet_pos N)
  have hg := Nat.cast_pos (α := ℝ) |>.mpr (A.positive N)
  have hh := hs.2.2.2.2
  rw [Growth.reserve,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,add_div,Growth.toll]
  apply add_le_add
  · have he : (A.packet N:ℝ) ≤ (level N:ℝ)^2 := by
      rw [hsz,Nat.cast_mul,sq]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (A.bounded N)) hz.le
    refine (div_le_div_of_nonneg_right he hl.le).trans_eq ?_
    rw [hh.1,Nat.cast_pow]
    field_simp
  · have hd : ((n/A.packet N : ℕ):ℝ) * A.packet N ≤ length N*(k:ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self n (A.packet N)).trans hn
    have heq : (A.packet N:ℝ) = (level N:ℝ)*A.g N := by rw [hsz,Nat.cast_mul]
    rw [heq] at hd
    have hu := mul_le_mul_of_nonneg_right hd
      (show 0 ≤ 2*(β+3) by positivity)
    have hq := mul_le_mul_of_nonneg_right hh.2
      (show 0 ≤ 2*((n/A.packet N:ℕ):ℝ)*A.g N by positivity)
    field_simp
    linarith only [hu,hq]

def Growth.target (β : ℝ) (N B : ℕ) :=
  (B/A.packet N)*(A.packet N-2*needed β N)

theorem Growth.target_le (β : ℝ) (N B : ℕ) : A.target β N B ≤ B :=
  (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ _)

theorem Growth.accounted (β : ℝ) (N n : ℕ) :
    n ≤ A.target β N n + A.reserve β N n := by
  have he := Nat.mul_le_mul_left (n/A.packet N)
    (show A.packet N ≤ (A.packet N-2*needed β N)+2*needed β N by omega)
  rw [Nat.mul_add] at he
  have h := Nat.lt_div_mul_add (a := n) (A.packet_pos N)
  unfold Growth.reserve Growth.target
  omega

end Controller
end UniversalDistillation
