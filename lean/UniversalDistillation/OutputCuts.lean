module

public import UniversalDistillation.ConfirmedDivergence

/-!
# Charging completed intervals at causal output cuts

The leaves are the all-pass records above a target. Only completed
intervals are charged. Their lengths and number can differ by record.
The input is a local comparison and disjoint accounting of first
failures. There is no sign constraint on the interval deficit.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Stops
open Finset Real Filter Online
open scoped Topology

open Memory

/-- The cap K bounds both the size of a completed release and the last
uncovered remainder. A fixed count cut can take K=w+1. -/
structure Paths (N : ℕ) (K r : ℝ) where
  leaves : ℕ
  weight : Fin leaves → ℝ
  positive : ∀ x, 0 ≤ weight x
  steps : Fin leaves → ℕ
  consumed : Fin leaves → ℕ → ℕ
  released : Fin leaves → ℕ → ℕ
  rank : Fin leaves → ℕ → ℝ
  half : Fin leaves → ℕ → ℝ
  zeroRank : ∀ x, rank x 0 = 0
  zeroHalf : ∀ x, half x 0 = 0
  terminal : ∀ x, 0 ≤ half x (steps x)
  input : ∀ x, (∑ j ∈ range (steps x), consumed x j) ≤ N
  cap : ∀ x j, j < steps x → (released x j:ℝ) ≤ K
  threshold : ∀ x, r ≤ K + ∑ j ∈ range (steps x), (released x j:ℝ)

variable {N : ℕ} {K r : ℝ} (P : Paths N K r)

def Paths.mass := ∑ x, P.weight x
def Paths.visits := ∑ x, P.weight x*(P.steps x:ℝ)
def Paths.spread (x : Fin P.leaves) :=
  ∑ j ∈ range (P.steps x), (P.rank x j-P.half x j)
def Paths.spectral := ∑ x, P.weight x*P.spread x

def Paths.deficit (κ : ℝ) (x : Fin P.leaves) (j : ℕ) :=
  (1+κ)*P.consumed x j + P.rank x j - P.half x (j+1) - P.released x j

def Paths.cost (κ : ℝ) :=
  ∑ x, P.weight x*∑ j ∈ range (P.steps x), exp (-(P.deficit κ x j)*log 2)

def Paths.debt (κ : ℝ) :=
  ∑ x, P.weight x*∑ j ∈ range (P.steps x), P.deficit κ x j

theorem Paths.visit_bound :
    P.mass*(r-K) ≤ P.visits*K := by
  rw [Paths.mass,Paths.visits,Finset.sum_mul,Finset.sum_mul]
  apply sum_le_sum
  intro x _
  have he := sum_le_sum (s := range (P.steps x))
    (fun j hj => P.cap x j (mem_range.mp hj))
  rw [sum_const,nsmul_eq_mul,card_range] at he
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [he,P.threshold x]) (P.positive x)

theorem Paths.telescope (κ : ℝ) (x : Fin P.leaves) :
    (∑ j ∈ range (P.steps x), P.deficit κ x j) =
      (1+κ)*(∑ j ∈ range (P.steps x), (P.consumed x j:ℝ)) -
      (∑ j ∈ range (P.steps x), (P.released x j:ℝ)) -
        P.half x (P.steps x)+P.spread x := by
  have he := sum_range_sub' (P.half x) (P.steps x)
  rw [P.zeroHalf,zero_sub,sum_sub_distrib] at he
  simp only [Paths.deficit,Paths.spread,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  linarith only [he]

theorem Paths.upper {κ : ℝ} (hκ : 0 ≤ κ) :
    P.debt κ ≤ P.mass*((1+κ)*N-r+K)+P.spectral := by
  rw [Paths.debt,Paths.mass,Paths.spectral,Finset.sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [P.telescope,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (P.positive x)
  have h := Nat.cast_le (α := ℝ) |>.mpr (P.input x)
  rw [Nat.cast_sum] at h
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+κ),
    P.threshold x,P.terminal x]

/-- The price bound can be supplied by the N+1 suffix alternatives,
or by the single nominal stationary law. A supporting line to the
exponential suffices, including for random interval counts. -/
theorem Paths.support (κ s : ℝ) :
    P.visits * (1+s*log 2) ≤
      P.debt κ * log 2 + exp (s*log 2)*P.cost κ := by
  have h (x : Fin P.leaves) (j : ℕ) :
      1+s*log 2 ≤ P.deficit κ x j*log 2 +
      exp (s*log 2)*exp (-(P.deficit κ x j)*log 2) := by
    rw [← Real.exp_add]
    linarith only [Real.add_one_le_exp (s*log 2 + -(P.deficit κ x j)*log 2)]
  rw [Paths.visits,Paths.debt,Paths.cost,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hs := sum_le_sum (s := range (P.steps x)) (fun j _ => h x j)
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at hs
  linarith only [mul_le_mul_of_nonneg_left hs (P.positive x)]

/-- Exact Jensen consequence. The mass times the conditional mean
number of completed intervals is P.visits. -/
theorem Paths.jensen {κ C : ℝ} (hc : 0 < C) (hcost : P.cost κ ≤ C) :
    P.visits * (log (P.visits/C)/log 2) ≤ P.debt κ := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  by_cases hv : 0 < P.visits
  · have h := P.support κ (log (P.visits/C)/log 2)
    rw [div_mul_cancel₀ _ h2.ne',Real.exp_log (div_pos hv hc)] at h
    have hh := mul_le_mul_of_nonneg_left hcost (div_pos hv hc).le
    rw [div_mul_cancel₀ _ hc.ne'] at hh
    rw [← mul_div_assoc,div_le_iff₀ h2]
    linarith only [h,hh]
  · have hn : 0 ≤ P.visits := sum_nonneg fun x _ =>
      mul_nonneg (P.positive _) (Nat.cast_nonneg _)
    have hz := le_antisymm (le_of_not_gt hv) hn
    rw [hz,zero_mul]
    unfold Paths.debt
    apply sum_nonneg
    intro x _
    have hle := single_le_sum (s := univ)
      (f := fun y => P.weight y*(P.steps y:ℝ))
      (fun y _ => mul_nonneg (P.positive y) (Nat.cast_nonneg _)) (mem_univ x)
    have he := le_antisymm (hle.trans hz.le) (mul_nonneg (P.positive x) (Nat.cast_nonneg _))
    rcases mul_eq_zero.mp he with h | h
    · rw [h,zero_mul]
    · have hh := Nat.cast_eq_zero.mp h
      simp [hh]

end Stops
end UniversalDistillation
