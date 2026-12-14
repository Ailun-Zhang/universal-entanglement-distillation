module

public import UniversalDistillation.FilteredGates
public import UniversalDistillation.Kraus

/-!
# Pairing each terminal map with its conjugate

At a single leaf the two laboratories can have different partitions
of their noisy output gates. Cauchy–Schwarz acts on the common list
of matrix elements. We also verify the group constants and the final
success-weighted exponential bound.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace LastFault
open Finset Real Filter
open scoped Topology

/-- X,Y are flattened arrays including the square roots of the positive
Schmidt weights and the common normalization. -/
theorem paired {I : Type*} [Fintype I] (X Y : I → ℂ) {a b : ℝ}
    (hx : (∑ i, ‖X i‖^2) ≤ a) (hy : (∑ i, ‖Y i‖^2) ≤ b) :
    ‖∑ i, X i*Y i‖ ≤ √(a*b) := by
  have ha : 0 ≤ a := (sum_nonneg fun i _ => sq_nonneg _).trans hx
  have hb : 0 ≤ b := (sum_nonneg fun i _ => sq_nonneg _).trans hy
  have hs := (Phase.product_overlap X Y).trans (mul_le_mul hx hy
    (sum_nonneg fun i _ => sq_nonneg _) ha)
  exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg ha hb)).mpr hs

def localFactor (p : ℝ) := (15-10*p)/(15-4*p)

theorem factor_range {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 15/16) :
    1/2 ≤ localFactor p ∧ localFactor p ≤ 1 := by
  have h : 0 < 15-4*p := by linarith
  rw [localFactor,le_div_iff₀ h,div_le_one h]
  constructor <;> linarith

theorem factor_identity {p : ℝ} (h0 : 0 ≤ p) (hp : p < 15/16) :
    localFactor p = (1+2*coefficient p)/(1+4*coefficient p) := by
  have h : 0 < 15-16*p := by linarith
  have h' : 0 < 15-4*p := by linarith
  have hc : 0 ≤ coefficient p := div_nonneg (by positivity) h.le
  rw [eq_div_iff (by positivity),localFactor,coefficient]
  generalize hu : 15-16*p = u at h ⊢
  generalize hv : 15-4*p = v at h' ⊢
  field_simp
  rw [← hu,← hv]
  ring

theorem pair_group {a : ℝ} (ha : 0 ≤ a) :
    (3+10*a)/(3+40*a) ≤ ((1+2*a)/(1+4*a))^2 := by
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ha,sq_nonneg a]

/-- The scalar replacement inequalities imply the local d-dimensional
coefficient for each conjugate pair. -/
theorem local_ratio {F S F₀ S₀ d A D : ℝ} (hd : 1 < d)
    (ht : 0 < S+F) (hF : 0 ≤ F₀) (hp : 0 ≤ A) (hD : A=(d^2-1)*D) (hn : 0 ≤ D)
    (h1 : S-S₀ ≤ (F-F₀)/(d-1)) (h2 : A*S₀+(1-D)*F₀ ≤ F) :
    S/(S+F) ≤ (d-1+A)/(d-1+d*A) := by
  have hd' := sub_pos.mpr hd
  have hdp : 0 < d := by linarith
  rw [le_div_iff₀ hd'] at h1
  rw [div_le_div_iff₀ ht (by positivity)]
  have h3 : 0 ≤ A-(d-1)*D := by
    rw [hD]
    have hx : 0 ≤ d^2-d := by nlinarith
    linarith only [mul_nonneg hx hn]
  linarith only [mul_le_mul_of_nonneg_left h1 hp,mul_le_mul_of_nonneg_left h2 hd'.le,
    mul_nonneg h3 hF,mul_nonneg hd'.le hF]

variable {H : Type*} [Fintype H]

/-- Expressed as an exponential so that the zero-noise endpoint needs
no special convention for real powers. For c=−ln Q/2 this is precisely
the Q-based joint-risk inequality. -/
theorem exponential_risk {c D m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m)
    (S F : H → ℝ) (Y B : H → ℕ) (hs : ∀ h, 0 ≤ S h) (hf : ∀ h, 0 ≤ F h)
    (leaves : ∀ h, S h * exp (c*(m*Y h-B h)) ≤ S h + F h)
    (bypass : yieldMass S B ≤ D)
    (k : ℕ) (hg : 0 < atLeast S Y k) :
    atLeast S Y k * (exp (c*max 0 (m*k-D/atLeast S Y k))-1) ≤ ∑ h, F h := by
  let G := atLeast S Y k
  let z := c*(m*k-D/G)
  by_cases h : m*k-D/G ≤ 0
  · rw [max_eq_left h,mul_zero,exp_zero,sub_self,mul_zero]
    exact sum_nonneg fun i _ => hf i
  rw [max_eq_right (le_of_not_ge h)]
  let t := exp z*(1+c*(m*k)-z)-1
  have he (i : H) :
      (if k ≤ Y i then S i else 0)*t - exp z*c*(S i*B i) ≤ F i := by
    split
    next hk =>
      have ha := Real.add_one_le_exp (c*(m*Y i-B i)-z)
      rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at ha
      have h1 := (mul_le_mul_of_nonneg_left ha (hs i)).trans (leaves i)
      have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hk)
        (show 0 ≤ exp z*c*S i*m from mul_nonneg
          (mul_nonneg (mul_nonneg (exp_pos _).le hc) (hs i)) hm)
      unfold t
      linarith only [h1,h2]
    next =>
      rw [zero_mul,zero_sub]
      exact (neg_nonpos.mpr (mul_nonneg (mul_nonneg (exp_pos _).le hc)
        (mul_nonneg (hs i) (Nat.cast_nonneg _)))).trans (hf i)
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_sub_distrib,← sum_mul,← Finset.mul_sum] at hh
  change G*t-exp z*c*yieldMass S B ≤ _ at hh
  have h1 := mul_le_mul_of_nonneg_left bypass (mul_nonneg (exp_pos z).le hc)
  have h2 : G*z = c*(m*k*G-D) := by
    have hG : 0 < G := hg
    unfold z
    field_simp
  change G*(exp z-1) ≤ _
  unfold t at hh
  linarith only [hh,h1,congrArg ((exp z)*·) h2]

end LastFault
end UniversalDistillation
