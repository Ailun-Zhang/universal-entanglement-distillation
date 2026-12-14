module

public import UniversalDistillation.Online

/-!
# One round of delayed test assignment

All probabilities in this file may be conditional on a fixed past. Each arm
has its own current mean bad fraction. A shared outcome table is unnecessary.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UniversalDistillation
namespace Online
open Finset

/-- Sampling an arm with mass c+d, followed by a fresh, delayed role coin.
Here c is the exploration mass per arm and d is its data mass. -/
theorem delayed_role {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    0 < c/(c+d) ∧ c/(c+d) ≤ 1 ∧
      (c+d)*(c/(c+d)) = c ∧ (c+d)*(1-c/(c+d)) = d := by
  have h := add_pos_of_pos_of_nonneg hc hd
  refine ⟨div_pos hc h, (div_le_one h).mpr (by linarith), ?_, ?_⟩
  · field_simp
  · field_simp
    ring

/-- Score in a data block with b/L = a, k logical pairs per tile,
and a fraction z of nonzero labels. -/
def score (a k z : ℝ) := a*(k-1-2*k*z)

/-- Importance-weighted score on the selected test arm with mismatch x. -/
def estimate (c a k x : ℝ) := a*(k-1-4*k*x)/c

/-- Conditional on the arm, the single-tile mismatch probability is z/2.
The two test outcomes together have mass c. -/
theorem unbiased {c : ℝ} (hc : 0 < c) (a k z : ℝ) :
    c*((1-z/2)*estimate c a k 0 + z/2*estimate c a k 1) = score a k z := by
  unfold estimate score
  field_simp
  ring

/-- The one-step drift is exactly zero after summing over mutually exclusive
test and data roles. The conditional z can change with the past. -/
theorem drift_zero {J : Type*} [Fintype J] {c : ℝ} (hc : 0 < c)
    (γ : ℝ) (p a k z : J → ℝ) :
    ∑ j, (c*((1-z j/2)*((1-γ)*p j*estimate c (a j) (k j) 0) +
              z j/2*((1-γ)*p j*estimate c (a j) (k j) 1)) -
          (1-γ)*p j*score (a j) (k j) (z j)) = 0 := by
  apply sum_eq_zero
  intro j _
  rw [← unbiased hc]
  ring

/-- Bounds the importance-weighted estimate and the actual data score by
the same A = 4K/c. These terms occur on disjoint roles. -/
theorem arm_bounds {c a k K z : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hk : 1 ≤ k) (hK : k ≤ K)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    |estimate c a k z| ≤ 4*K/c ∧ |score a k z| ≤ 4*K/c := by
  have hpos : 0 ≤ k := by linarith
  have hkz := mul_nonneg hpos hz
  have hkz1 := mul_le_mul_of_nonneg_left hz1 hpos
  have hraw {t : ℝ} (ht : |t| ≤ 4*K) : |a*t| ≤ 4*K := by
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans ht
  constructor
  · rw [estimate, abs_div, abs_of_pos hc]
    apply div_le_div_of_nonneg_right _ hc.le
    exact hraw (abs_le.mpr ⟨by linarith, by linarith⟩)
  · apply le_trans _ (le_div_self (by linarith : 0 ≤ 4*K) hc hc1)
    exact hraw (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- At most one estimate can be nonzero. In a data round the estimate
vanishes. In a test round the realized data score vanishes. -/
theorem drift_bound {A b x y : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : |x| ≤ A) (hy : |y| ≤ A) (roles : x = 0 ∨ y = 0) :
    |b*x-y| ≤ A := by
  rcases roles with rfl | rfl
  · simpa using hy
  · rw [sub_zero,abs_mul,abs_of_nonneg hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb1).trans hx

end Online
end UniversalDistillation
