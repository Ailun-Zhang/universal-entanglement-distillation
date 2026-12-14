module

public import UniversalDistillation.ErgodicRate
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Bounded test functions of the reported rate

We work on the extended real line to include components with infinite
capacity. Bounded continuous test functions reduce the distributional
claim for mixtures to a scalar dominated-convergence argument.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

variable {S : Type*} {M : Task S} {P : Portfolio M}
  {T : ∀ N, Run (P.design N)}

def expectation (T : ∀ N, Run (P.design N)) (N : ℕ) (f : ℕ → ℝ) :=
  ∑ w, (T N).μ w * f ((T N).Y w)

def testValue (T : ∀ N, Run (P.design N)) (f : EReal → ℝ) (N : ℕ) :=
  expectation T N (fun y => f (((y:ℝ)/N : ℝ):EReal))

theorem test_bound (f : EReal → ℝ) {K : ℝ} (hb : ∀ x, |f x| ≤ K)
    (T : ∀ N, Run (P.design N)) (N : ℕ) : |testValue T f N| ≤ K := by
  unfold testValue expectation
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hc : (∑ w, (T N).μ w*K) = K := by rw [← sum_mul,(T N).total,one_mul]
  refine le_trans (sum_le_sum ?_) hc.le
  intro w _
  rw [abs_mul,abs_of_nonneg ((T N).nonneg w)]
  exact mul_le_mul_of_nonneg_left (hb _) ((T N).nonneg w)

private theorem expectation_control (f : EReal → ℝ) {K : ℝ} (hb : ∀ x, |f x| ≤ K)
    (T : ∀ N, Run (P.design N)) (N : ℕ) (L : EReal)
    {ε : ℝ} (he : 0 < ε) (bad : Fin (T N).n → Prop) [DecidablePred bad]
    (hn : ∀ w, ¬bad w → dist (f (sampleRate T N w)) (f L) < ε) :
    dist (testValue T f N) (f L) ≤
      ε + (2*K) * ∑ w, if bad w then (T N).μ w else 0 := by
  have hs : testValue T f N - f L =
      ∑ w, (T N).μ w * (f (sampleRate T N w)-f L) := by
    simp only [testValue,expectation,sampleRate,mul_sub,sum_sub_distrib]
    rw [← Finset.sum_mul,(T N).total,one_mul]
  rw [Real.dist_eq,hs]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hsum : ε = ∑ w, (T N).μ w * ε := by rw [← sum_mul,(T N).total,one_mul]
  conv_rhs => lhs; rw [hsum]
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hp := (T N).nonneg w
  rw [abs_mul,abs_of_nonneg hp]
  split
  next =>
    have h := (abs_sub _ _).trans (add_le_add (hb (sampleRate T N w)) (hb L))
    linarith only [mul_le_mul_of_nonneg_left h hp, mul_nonneg hp he.le]
  next h =>
    rw [mul_zero,add_zero,← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (hn w h).le hp

theorem capacity_nonnegative (M : Task S) (x : S) : 0 ≤ M.capacity x := by
  rw [← EReal.coe_zero]
  exact le_iSup_of_le 0 (le_iSup_of_le (M.fixed_zero x) le_rfl)

theorem ergodic_test {x : S} {V : ∀ N, Verified (T N) (P.clock.s N)}
    (hmenu : Covers P.menu) (hw : Windows P x T) (h : ErgodicInput x V)
    (f : EReal → ℝ) (hf : Continuous f) {K : ℝ} (hb : ∀ y, |f y| ≤ K) :
    Tendsto (testValue T f) atTop (𝓝 (f (M.capacity x))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  by_cases hi : M.capacity x = ⊤
  · have ht := (hf.tendsto ⊤).comp EReal.tendsto_coe_atTop
    obtain ⟨b,hb'⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (ε/2) he)
    let R := max b 0
    have hsmall := (infinite_capacity hmenu hw hi R (le_max_right _ _)).const_mul (2*K)
    rw [mul_zero] at hsmall
    filter_upwards [hsmall.eventually (eventually_lt_nhds he),eventually_gt_atTop (0:ℕ)]
      with N hs hn
    have hh := expectation_control f hb T N ⊤ he
      (fun w => ((T N).Y w:ℝ) < N*R) (fun w hlow =>
        hb' (sampleRate T N w) (le_trans (le_max_left b 0)
          ((le_div_iff₀' (Nat.cast_pos.mpr hn)).mpr (le_of_not_gt hlow))))
    rw [hi]
    refine lt_of_le_of_lt hh ?_
    change 2*K*shortfall P T R N < ε/2 at hs
    change ε/2 + 2*K*shortfall P T R N < ε
    linarith
  have hbot : M.capacity x ≠ ⊥ := ne_of_gt
    (lt_of_lt_of_le (by exact EReal.bot_lt_coe 0) (by simpa using capacity_nonnegative M x))
  let D := (M.capacity x).toReal
  have hd : M.capacity x = (D:EReal) := (EReal.coe_toReal hi hbot).symm
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp
    ((hf.comp continuous_coe_real_ereal).continuousAt (x := D)) (ε/2) he
  have hsmall := (ergodic_convergence hmenu hw h hd hδ).const_mul (2*K)
  rw [mul_zero] at hsmall
  filter_upwards [hsmall.eventually (eventually_lt_nhds he)] with N hs
  have hh := expectation_control f hb T N (D:EReal) he
    (fun w => δ ≤ |sampleRate T N w-D|) (fun _ hn => hnear (by
      rw [Real.dist_eq]; exact lt_of_not_ge hn))
  rw [hd]
  change 2*K*deviation T D δ N < ε/2 at hs
  refine lt_of_le_of_lt hh ?_
  change ε/2 + 2*K*deviation T D δ N < ε
  linarith

end Delivery
end UniversalDistillation
