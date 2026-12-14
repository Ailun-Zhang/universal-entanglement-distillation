module

public import UniversalDistillation.MemoryLower
public import UniversalDistillation.TwoFans

/-!
# The sharp verifier memory coefficient

A register of q pairs accommodates every fixed prior Bell word.
The verifier uses two commuting fanouts on each data pair and one
terminal symplectic permutation. At most N verified portions need a
union bound. The claim concerns the verifier register and its risk.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Memory
open Finset Real Filter Online
open scoped Topology

open Pauli Rolling

def needed (β : ℝ) (N : ℕ) :=
  max 2 ⌈log ((N:ℝ)^(β+1)+1)/log 4⌉₊

theorem enough_ports (β : ℝ) (N : ℕ) : 2 ≤ needed β N := le_max_left _ _

private theorem charge_power (β : ℝ) {N : ℕ} (hn : 0 < N) :
    (N:ℝ)^(β+1)+1 ≤ 4^(needed β N) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 4)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
  apply (div_le_iff₀ hl).mp
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem verifier_budget (β : ℝ) {N : ℕ} (hn : 0 < N) :
    N * price (needed β N) ≤ budget β N := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hq : 0 < needed β N := (show 0 < 2 by decide).trans_le (enough_ports β N)
  have hd := denominator hq
  have hb := Real.rpow_pos_of_pos hp β
  have hh := charge_power β hn
  rw [Real.rpow_add hp,Real.rpow_one] at hh
  unfold price budget
  field_simp
  linarith only [hh]

/-- Actual error mass for one portion. A clean data and memory word
cannot corrupt the delivered output. For all other words an error
requires a match. A failed comparison always aborts the portion. -/
structure Portion (q : ℕ) where
  records : ℕ
  μ : Fin records → ℝ
  memory : Fin records → Label q
  suffix : Fin records → Label q
  data : Fin records → List Data
  err : Fin records → ℝ
  nonnegative : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i ≤ 1
  sound : ∀ i, memory i = 0 → clean (data i) → err i = 0
  matched : ∀ i, err i ≤ rolling (suffix i) (data i) (memory i)

def Portion.risk {q : ℕ} (P : Portion q) := ∑ i, P.μ i*P.err i

theorem Portion.safe {q : ℕ} (P : Portion q) (hq : 2 ≤ q) : P.risk ≤ price q := by
  classical
  have hp : 0 ≤ price q := (one_div_pos.mpr (denominator (by omega))).le
  refine le_trans ?_ (mul_le_of_le_one_left hp P.mass)
  rw [Finset.sum_mul,Portion.risk]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (P.nonnegative i)
  by_cases h : P.memory i ≠ 0 ∨ ¬ clean (P.data i)
  · exact (P.matched i).trans (two_fan_bound hq _ _ _ h)
  · push Not at h
    exact (P.sound i h.1 h.2).trans_le hp

theorem all_portions (β : ℝ) {N m : ℕ} (hn : 0 < N) (hm : m ≤ N)
    (P : Fin m → Portion (needed β N)) :
    (∑ i, (P i).risk) ≤ budget β N := by
  have hp : 0 ≤ price (needed β N) :=
    (one_div_pos.mpr (denominator ((show 0 < 2 by decide).trans_le (enough_ports β N)))).le
  have hh := sum_le_sum (s := univ) (fun i _ => (P i).safe (enough_ports β N))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hp).trans
    (verifier_budget β hn))

private theorem fee_bounds {β : ℝ} (hβ : 0 < β) {N : ℕ} (hn : 1 < N) :
    ((1+β)/2)*logs N ≤ (needed β N:ℝ) ∧
    (needed β N:ℝ) ≤ ((1+β)/2)*logs N + 2 := by
  let x := (N:ℝ)^(β+1)
  have hp : (1:ℝ) < N := by exact_mod_cast hn
  have hn0 : 0 < (N:ℝ) := by positivity
  have hx : 1 ≤ x := Real.one_le_rpow hp.le (by positivity)
  have hx0 := zero_lt_one.trans_le hx
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h4 := Real.log_pos (by norm_num : (1:ℝ)<4)
  have hlog : log x / log 4 = ((1+β)/2)*logs N := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,logs]
    unfold x
    rw [Real.log_rpow hn0]
    push_cast
    ring
  rw [← hlog]
  have hlow := Real.log_le_log hx0 (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
  have hhi := Real.log_le_log (show 0 < x+1 by positivity) (show x+1 ≤ 2*x by linarith)
  rw [Real.log_mul (by norm_num) hx0.ne'] at hhi
  have hle : log 2 ≤ log 4 := Real.log_le_log (by norm_num) (by norm_num)
  unfold needed
  rw [Nat.cast_max,Nat.cast_ofNat]
  constructor
  · exact le_max_of_le_right ((div_le_div_of_nonneg_right hlow h4.le).trans (Nat.le_ceil _))
  · have hc := Nat.ceil_lt_add_one
      (div_nonneg (Real.log_nonneg (show 1 ≤ x+1 by linarith)) h4.le)
    apply max_le
    · exact le_add_of_nonneg_left (div_nonneg (Real.log_nonneg hx) h4.le)
    · refine hc.le.trans ?_
      field_simp
      linarith only [hhi,hle]

/-- The constant (1+β)/2 is attained by the streaming check itself.
No assumption on the distribution of earlier data labels enters. -/
theorem verifier_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => (needed β N:ℝ)/logs N) atTop (𝓝 ((1+β)/2)) := by
  have hh := (logs_grow.const_div_atTop 2).const_add ((1+β)/2)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [logs_grow.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (1:ℕ)] with N hl hn
    exact (le_div_iff₀ hl).mpr (fee_bounds hβ hn).1
  · filter_upwards [logs_grow.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (1:ℕ)] with N hl hn
    change (needed β N:ℝ)/logs N ≤ ((1+β)/2)+2/logs N
    rw [div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
    exact (fee_bounds hβ hn).2

end Memory
end UniversalDistillation
