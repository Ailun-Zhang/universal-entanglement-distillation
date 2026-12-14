module

public import UniversalDistillation.Accounting
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting the admissible list and charging the rounded hash length

A tilt by a / ((1-a) 4^k) bounds the Hamming ball without asymptotic
Stirling estimates or a requirement that the threshold be integral.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace UniversalDistillation
namespace Budget
open Real Finset

def volume (n k h : ℕ) : ℝ :=
  ∑ i ∈ range (h+1), ((4:ℝ)^k - 1)^i * (n.choose i : ℝ)

def binaryEntropy (a : ℝ) : ℝ :=
  -(a*log a + (1-a)*log (1-a)) / log 2

def perTile (k : ℕ) (a : ℝ) : ℝ := binaryEntropy a + 2*k*a

def tilt (k : ℕ) (a : ℝ) : ℝ := a/((1-a)*4^k)

theorem volume_one (n k h : ℕ) : 1 ≤ volume n k h := by
  have hk : 0 ≤ (4:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold volume
  have hs := Finset.single_le_sum (s := range (h+1))
    (f := fun i => ((4:ℝ)^k - 1)^i * (n.choose i : ℝ))
    (fun i _ => mul_nonneg (pow_nonneg hk _) (Nat.cast_nonneg _))
    (show (0:ℕ) ∈ range (h+1) by simp)
  simpa only [pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one] using hs

lemma tilt_bounds (k : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    0 < tilt k a ∧ tilt k a ≤ 1 := by
  have h1 : 0 < 1-a := by linarith
  have hk : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  unfold tilt
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  linarith only [ha', mul_le_mul_of_nonneg_left hk h1.le]

theorem tilted_count {n h : ℕ} (k : ℕ) (hh : h ≤ n) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/2) :
    volume n k h * tilt k a ^ h ≤ (1/(1-a))^n := by
  obtain ⟨hz,hz'⟩ := tilt_bounds k ha ha'
  have h4 : 0 ≤ (4:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  let z := tilt k a
  let f := fun i => (((4:ℝ)^k - 1)*z)^i * (n.choose i : ℝ)
  have hf : ∀ i, 0 ≤ f i := fun i =>
    mul_nonneg (pow_nonneg (mul_nonneg h4 hz.le) _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ range (h+1), f i := by
      rw [volume, sum_mul]
      apply sum_le_sum
      intro i hi
      have hpow : z^h ≤ z^i := pow_le_pow_of_le_one hz.le hz' (Nat.le_of_lt_succ (mem_range.mp hi))
      apply (mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg h4 _)
        (Nat.cast_nonneg _))).trans
      unfold f
      rw [mul_pow]
      exact le_of_eq (by ring)
    _ ≤ ∑ i ∈ range (n+1), f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hh)) (fun i _ _ => hf i)
    _ = (((4:ℝ)^k-1)*z+1)^n := by
      rw [add_pow]
      simp only [f, one_pow, mul_one]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (add_nonneg (mul_nonneg h4 hz.le) zero_le_one)
      have h1 : 0 < 1-a := by linarith
      have e : (4:ℝ)^k*z+1 = 1/(1-a) := by
        unfold z tilt
        field_simp
        ring
      rw [← e]
      exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hz.le) le_rfl

/-- The cutoff h need only be at most n times a. Thus the theorem also
covers h=0 by choosing any strictly positive envelope a. -/
theorem entropy_charge {n h : ℕ} (k : ℕ) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/2) (hh : (h:ℝ) ≤ n*a) :
    log (volume n k h) / log 2 ≤ n * perTile k a := by
  have hn : (0:ℝ) ≤ n := by positivity
  have h1 : 0 < 1-a := by linarith
  have hle : h ≤ n := by
    have htt := hh.trans (mul_le_of_le_one_right hn (show a ≤ 1 by linarith))
    exact_mod_cast htt
  have hv : 0 < volume n k h := lt_of_lt_of_le zero_lt_one (volume_one _ _ _)
  obtain ⟨hz,hz'⟩ := tilt_bounds k ha ha'
  have hlog := log_le_log (mul_pos hv (pow_pos hz h)) (tilted_count k hle ha ha')
  rw [log_mul hv.ne' (pow_pos hz h).ne', log_pow, log_pow,
    log_div one_ne_zero h1.ne',log_one] at hlog
  have hcmp := mul_le_mul_of_nonpos_right hh (Real.log_nonpos hz.le hz')
  have htilt : log (tilt k a) = log a - (log (1-a)+k*(2*log 2)) := by
    rw [tilt,log_div ha.ne' (by positivity),
      log_mul h1.ne' (by positivity),log_pow,show (4:ℝ) = (2:ℝ)^2 by norm_num,log_pow]
    norm_num
  rw [htilt] at hcmp hlog
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ h2,perTile,binaryEntropy]
  field_simp
  linarith only [hcmp,hlog]

/-- A one-bit ceiling overhead in addition to the list and hash budgets. -/
theorem rounded_charge {n h : ℕ} (k : ℕ) {a η : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/2) (hh : (h:ℝ) ≤ n*a)
    (hη : 0 < η) (hη' : η ≤ 1) :
    (checks (volume n k h) η : ℝ) ≤ n * perTile k a + log (1/η)/log 2 + 1 := by
  have hv := volume_one n k h
  have hv' : 0 < volume n k h := zero_lt_one.trans_le hv
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hy : 1 ≤ volume n k h / η := (one_le_div hη).mpr (hη'.trans hv)
  have hc := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hy) h2.le)
  unfold checks
  apply hc.le.trans
  rw [log_div hv'.ne' hη.ne', log_div one_ne_zero hη.ne', log_one, sub_div, sub_div, zero_div]
  linarith only [entropy_charge k ha ha' hh]

@[fun_prop] theorem binaryEntropy_continuous : Continuous binaryEntropy := by
  have h := Real.continuous_mul_log
  unfold binaryEntropy
  exact ((h.add (h.comp (continuous_const.sub continuous_id'))).neg).div_const _

@[simp] theorem perTile_zero (k : ℕ) : perTile k 0 = 0 := by
  simp [perTile,binaryEntropy]

@[fun_prop] theorem perTile_continuous (k : ℕ) : Continuous (perTile k) := by
  unfold perTile
  fun_prop

end Budget
end UniversalDistillation
