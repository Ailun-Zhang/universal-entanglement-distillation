module

public import UniversalDistillation.ErgodicTest
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# A measurable mixture of ergodic histories

The input is a decomposition and the finite-length law of total
expectation for the single protocol. No component rate is assumed
measurable. We obtain its measurability from rational thresholds and
the already proved operational rate identity.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open MeasureTheory
variable {S : Type*} {M : Task S} {P : Portfolio M}
  {A : Type*} [MeasurableSpace A] {μ : Measure A}
  {x : S} {component : A → S}

structure Mixture (P : Portfolio M) (μ : Measure A) (x : S) (component : A → S) where
  mixed : Experiment P x
  part : ∀ a, Experiment P (component a)
  measurable : ∀ N f, Measurable (fun a => expectation (part a).paths N f)
  affine : ∀ N f, expectation mixed.paths N f =
    ∫ a, expectation (part a).paths N f ∂μ
  ergodic : ∀ᵐ a ∂μ, ErgodicInput (component a) (part a).verified

variable (L : Mixture P μ x component)

def Mixture.lower (R : ℝ) (N : ℕ) (a : A) := shortfall P (L.part a).paths R N

private theorem short_expectation (T : ∀ N, Run (P.design N)) (R : ℝ) (N : ℕ) :
    shortfall P T R N = expectation T N (fun y => if (y:ℝ) < N*R then 1 else 0) := by
  simp [shortfall,Run.short,expectation,mul_ite]

theorem Mixture.lower_measurable (R : ℝ) (N : ℕ) : Measurable (L.lower R N) := by
  unfold Mixture.lower
  simp only [short_expectation]
  exact L.measurable _ _

theorem Mixture.lower_average (R : ℝ) (N : ℕ) :
    (∫ a, L.lower R N a ∂μ) = shortfall P L.mixed.paths R N := by
  simp only [Mixture.lower,short_expectation]
  exact (L.affine _ _).symm

theorem Mixture.lower_range (R : ℝ) (N : ℕ) (a : A) :
    0 ≤ L.lower R N a ∧ L.lower R N a ≤ 1 := by
  refine ⟨short_nonnegative _ _ _ _,?_⟩
  unfold Mixture.lower shortfall Run.short
  refine le_trans (sum_le_sum ?_) ((L.part a).paths N).total.le
  intro w _
  split
  · exact le_rfl
  · exact ((L.part a).paths N).nonneg w

include L in
theorem Mixture.rate_measurable (hmenu : Covers P.menu) :
    Measurable (fun a => M.capacity (component a)) := by
  classical
  apply measurable_of_Ioi
  intro r
  by_cases hr : r < 0
  · have h : (fun a => M.capacity (component a)) ⁻¹' Set.Ioi r = Set.univ := by
      ext a
      exact iff_of_true (hr.trans_le (capacity_nonnegative _ _)) (Set.mem_univ _)
    rw [h]
    exact MeasurableSet.univ
  let B := fun q : ℚ => {a : A | Tendsto (fun N => L.lower (q:ℝ) N a) atTop (𝓝 0)}
  let C := fun q : ℚ => if r < ((q:ℝ):EReal) then B q else ∅
  have he : (fun a => M.capacity (component a)) ⁻¹' Set.Ioi r = ⋃ q : ℚ, C q := by
    ext a
    change r < M.capacity (component a) ↔ _
    constructor
    · intro h
      obtain ⟨q,hq,hq'⟩ := EReal.lt_iff_exists_rat_btwn.mp h
      have h0 : 0 ≤ (q:ℝ) := EReal.coe_nonneg.mp ((le_of_not_gt hr).trans hq.le)
      refine Set.mem_iUnion.mpr ⟨q,?_⟩
      rw [show C q = B q from ite_eq_left hq]
      exact high_probability P hmenu (L.part a).windows h0 hq'
    · intro h
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp h
      by_cases hh : r < ((q:ℝ):EReal)
      · rw [show C q = B q from ite_eq_left hh] at hq
        have h0 : 0 ≤ (q:ℝ) := EReal.coe_nonneg.mp ((le_of_not_gt hr).trans hh.le)
        have hw := truncation_converse (L.part a).verified (L.part a).crop h0 hq
        exact hh.trans_le (le_iSup_of_le (q:ℝ) (le_iSup_of_le hw le_rfl))
      · simp [C,hh] at hq
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  unfold C
  split
  · exact measurableSet_tendsto (𝓝 0) (L.lower_measurable q)
  · exact MeasurableSet.empty

variable [IsProbabilityMeasure μ]

/-- Weak convergence of the full yield law, including components of
infinite capacity. The observable is any bounded continuous real test
on the extended real line. -/
theorem Mixture.distribution (hmenu : Covers P.menu) (f : EReal → ℝ)
    (hf : Continuous f) {K : ℝ} (hb : ∀ y, |f y| ≤ K) :
    Tendsto (testValue L.mixed.paths f) atTop
      (𝓝 (∫ a, f (M.capacity (component a)) ∂μ)) := by
  let g := fun N a => testValue (L.part a).paths f N
  have hm (N : ℕ) : AEStronglyMeasurable (g N) μ :=
    (L.measurable N (fun y => f (((y:ℝ)/N:ℝ):EReal))).aestronglyMeasurable
  have hc (N : ℕ) : ∀ᵐ a ∂μ, ‖g N a‖ ≤ K := ae_of_all _ fun a => by
    rw [Real.norm_eq_abs]
    exact test_bound f hb (L.part a).paths N
  have ht : ∀ᵐ a ∂μ, Tendsto (fun N => g N a) atTop
      (𝓝 (f (M.capacity (component a)))) := by
    filter_upwards [L.ergodic] with a ha
    exact ergodic_test hmenu (L.part a).windows ha f hf hb
  have h := tendsto_integral_of_dominated_convergence
    (f := fun a => f (M.capacity (component a))) (fun _ => K) hm (integrable_const K) hc ht
  exact h.congr (fun N => (L.affine N (fun y => f (((y:ℝ)/N:ℝ):EReal))).symm)

end Delivery
end UniversalDistillation
