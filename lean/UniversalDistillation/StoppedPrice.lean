module

public import UniversalDistillation.OutputCuts

/-!
# Comparison budgets for stopped intervals

The proof first aggregates local stopped-record inequalities. Each
positive comparison mass is charged once within its own alternative
experiment, after separating the first failed tests. A stationary
comparison can use one reference experiment throughout.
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

variable {N : ℕ} {K r κ : ℝ} {P : Paths N K r}

/-- A completed interval can have several future continuations. A
nonnegative charge is disintegrated among their leaves, with its sum
bounded by the corresponding first-failure probability in each test.
The fixed index can represent the input count at the start of a cut. -/
structure Comparisons (P : Paths N K r) (κ : ℝ) (m : ℕ) (ε η : ℝ) where
  index : Fin P.leaves → ℕ → Fin m
  failure : Fin P.leaves → ℕ → ℝ
  local_bound : ∀ x j, j < P.steps x →
    η * (P.weight x * exp (-(P.deficit κ x j)*log 2)) ≤ 2*failure x j
  disjoint : ∀ a, (∑ x, ∑ j ∈ range (P.steps x),
    if index x j = a then failure x j else 0) ≤ ε

theorem comparison_sum {m : ℕ} {ε η : ℝ} (Q : Comparisons P κ m ε η) :
    η*P.cost κ ≤ 2*m*ε := by
  have ht := sum_le_sum (s := univ) (fun i _ => Q.disjoint i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_comm] at ht
  have he (x : Fin P.leaves) :
      (∑ a, ∑ j ∈ range (P.steps x), if Q.index x j = a then Q.failure x j else 0) =
      ∑ j ∈ range (P.steps x), Q.failure x j := by rw [sum_comm]; simp
  simp only [he] at ht
  rw [mul_assoc (2:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num))
  simp only [Paths.cost,Finset.mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun j hj => Q.local_bound x j (mem_range.mp hj)

theorem suffix_cost {ε : ℝ} (Q : Comparisons P 0 (N+1) ε 1) :
    P.cost 0 ≤ 2*(N+1:ℝ)*ε := by
  simpa using comparison_sum Q

theorem stationary_cost {ε η : ℝ} (hη : 0 < η) (Q : Comparisons P κ 1 ε η) :
    P.cost κ ≤ 2*ε/η := by
  rw [le_div_iff₀' hη]
  simpa using comparison_sum Q

/-- Finite Jensen bound in mass form. No normalization is needed for
the all-pass event, even at zero mean interval count. -/
theorem stopped_jensen {B : ℝ} (hκ : 0 ≤ κ) (hb : 0 < B) (he : P.cost κ ≤ B) :
    P.visits * (log (P.visits/B)/log 2) ≤
      P.mass*((1+κ)*N-r+K)+P.spectral :=
  (P.jensen hb he).trans (P.upper hκ)

/-- Testing the supporting line at s gives a second form that is
convenient in the scaling limit. A nonzero defect is charged per visit. -/
theorem stopped_finite {p d s X : ℝ}
    (hk : 0 ≤ K) (hκ : 0 ≤ κ) (hp : 0 < p) (hm : p ≤ P.mass)
    (hs : d ≤ s) (hx : 0 ≤ X) (he : P.spectral ≤ d*P.visits)
    (hc : exp (s*log 2)*P.cost κ ≤ X*(p*log 2)) :
    (r-K)*(s-d) ≤ K*((1+κ)*N-r+K+X) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hv : 0 ≤ P.visits := sum_nonneg fun i _ =>
    mul_nonneg (P.positive i) (Nat.cast_nonneg _)
  have ht := P.support κ s
  have hu := mul_le_mul_of_nonneg_right (P.upper hκ) h2.le
  have hd := mul_le_mul_of_nonneg_right he h2.le
  have ha := mul_le_mul_of_nonneg_right hm (mul_nonneg hx h2.le)
  have h1 : P.visits*(s-d) ≤ P.mass*((1+κ)*N-r+K+X) := by
    apply (mul_le_mul_iff_left₀ h2).mp
    linarith only [ht,hu,hd,ha,hc,hv]
  apply (mul_le_mul_iff_right₀ (hp.trans_le hm)).mp
  linarith only [mul_le_mul_of_nonneg_right P.visit_bound (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left h1 hk]

end Stops
end UniversalDistillation
