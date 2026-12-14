module

public import UniversalDistillation.Hoeffding

/-!
# Finite-history martingale calibration

The sample space may encode all transcript records and virtual data labels.
Conditioning is a finite sum, so histories of mass zero need no convention.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace UniversalDistillation
namespace Online
open Real Finset

variable {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H]

def fiber (μ : Ω → ℝ) (h : Ω → H) (u : H) (w : Ω) :=
  if h w = u then μ w else 0

theorem split_expectation (μ : Ω → ℝ) (h : Ω → H) (y : H → ℝ) (z : Ω → ℝ) :
    (∑ w, μ w * (y (h w) * z w)) =
      ∑ u, y u * ∑ w, fiber μ h u w * z w := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun u w => y u * (fiber μ h u w * z w))]
  apply sum_congr rfl
  intro w _
  simp [fiber, ite_mul, mul_ite]
  ring

/-- A single history partition. The current cumulative sum is y(h).
The new increment d is conditionally centered on every fiber. -/
theorem conditional_step {μ d : Ω → ℝ} (hμ : ∀ w, 0 ≤ μ w)
    (h : Ω → H) (y : H → ℝ) {A l : ℝ} (hl : 0 ≤ l)
    (hd : ∀ w, |d w| ≤ A) (hz : ∀ u, ∑ w, fiber μ h u w * d w = 0) :
    (∑ w, μ w * exp (l * (y (h w) + d w))) ≤
      (∑ w, μ w * exp (l * y (h w))) * exp (l^2*A^2/2) := by
  simp only [mul_add,Real.exp_add]
  rw [split_expectation μ h (fun u => exp (l*y u)) (fun w => exp (l*d w))]
  have hr := split_expectation μ h (fun u => exp (l*y u)) (fun _ => (1:ℝ))
  simp only [mul_one] at hr
  rw [hr,Finset.sum_mul]
  apply sum_le_sum
  intro u _
  have hp (w : Ω) : 0 ≤ fiber μ h u w := by
    unfold fiber
    split
    · exact hμ w
    · exact le_rfl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (centered_moment hp (hz u) hd hl) (exp_pos _).le

def cumulative (d : ℕ → Ω → ℝ) (m : ℕ) (w : Ω) := ∑ t ∈ range m, d t w

/-- A finite martingale-difference representation. Histories can be
refined by arbitrary past observations. -/
structure History (μ : Ω → ℝ) (d : ℕ → Ω → ℝ) (h : ℕ → Ω → H)
    (y : ℕ → H → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ μ w
  total : ∑ w, μ w = 1
  bound : ∀ t w, |d t w| ≤ A
  previous : ∀ t w, cumulative d t w = y t (h t w)
  centered : ∀ t u, ∑ w, fiber μ (h t) u w * d t w = 0

variable {μ : Ω → ℝ} {d : ℕ → Ω → ℝ} {h : ℕ → Ω → H}
    {y : ℕ → H → ℝ} {A : ℝ}

theorem mgf_history (law : History μ d h y A) (m : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    (∑ w, μ w * exp (l * cumulative d m w)) ≤ exp (m*(l^2*A^2/2)) := by
  induction m with
  | zero => simp [cumulative,law.total]
  | succ m ih =>
    have hs (w : Ω) : cumulative d (m+1) w = y m (h m w) + d m w := by
      rw [← law.previous,cumulative,cumulative, sum_range_succ]
    simp only [hs, Nat.cast_succ,add_mul,one_mul,exp_add]
    have hh := conditional_step law.nonneg (h m) (y m) hl (law.bound m) (law.centered m)
    simp only [law.previous] at ih
    exact hh.trans (mul_le_mul_of_nonneg_right ih (exp_pos _).le)

theorem exponential_history_tail (law : History μ d h y A) (m : ℕ) {l : ℝ}
    (hl : 0 ≤ l) (r : ℝ) :
    (∑ w, if r ≤ cumulative d m w then μ w else 0) ≤
    exp (m*(l^2*A^2/2) - l*r) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), Finset.sum_mul]
  refine le_trans ?_ (mgf_history law m hl)
  apply sum_le_sum
  intro w _
  split
  next hr =>
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hr hl)) (law.nonneg w)
  next =>
    rw [zero_mul]
    exact mul_nonneg (law.nonneg w) (exp_pos _).le

/-- Azuma's one-sided bound with the threshold used by the online decoder. -/
theorem azuma (law : History μ d h y A) {m : ℕ} (hm : 0 < m)
    (ha : 0 < A) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    (∑ w, if A*Real.sqrt (2*m*log (1/ξ)) ≤ cumulative d m w then μ w else 0) ≤ ξ := by
  let s := Real.sqrt (2*m*log (1/ξ))
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlog : 0 ≤ log (1/ξ) := Real.log_nonneg ((one_le_div hξ).mpr hξ1)
  have hs : s^2 = 2*m*log (1/ξ) := Real.sq_sqrt (by positivity)
  have hsn : 0 ≤ s := Real.sqrt_nonneg _
  have hl : 0 ≤ s/(m*A) := by positivity
  refine le_trans (exponential_history_tail law m hl (A*s)) ?_
  have he : (m:ℝ)*((s/(m*A))^2*A^2/2) - (s/(m*A))*(A*s) = log ξ := by
    rw [one_div,Real.log_inv] at hs
    field_simp
    linarith only [hs]
  rw [he,Real.exp_log hξ]

end Online
end UniversalDistillation
