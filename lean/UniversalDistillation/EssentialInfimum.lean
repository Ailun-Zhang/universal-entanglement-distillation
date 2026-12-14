module

public import UniversalDistillation.Mixture

/-!
# Fixed rate of a general stationary mixture

A rate below the essential infimum works in mean by dominated
convergence. In the opposite direction a component of lower rate has
shortfall tending to one. Integrating on this event excludes positive
measure below any rate guaranteed on the mixture.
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
  {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
  {x : S} {component : A → S} (L : Mixture P μ x component)

private theorem high_short {x : S} (E : Experiment P x)
    (hmenu : Covers P.menu) (h : ErgodicInput x E.verified)
    {R : ℝ} (hr : M.capacity x < (R:EReal)) :
    Tendsto (shortfall P E.paths R) atTop (𝓝 1) := by
  have ht : M.capacity x ≠ ⊤ := ne_of_lt (hr.trans (EReal.coe_lt_top R))
  have hb : M.capacity x ≠ ⊥ := ne_of_gt
    (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa using capacity_nonnegative M x))
  let D := (M.capacity x).toReal
  have hd : M.capacity x = (D:EReal) := (EReal.coe_toReal ht hb).symm
  have hp : 0 < R-D := sub_pos.mpr (EReal.coe_lt_coe_iff.mp (hd.symm.trans_lt hr))
  have hu := upper_zero hmenu E.windows h hd hp
  rw [add_sub_cancel] at hu
  have hh := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub hu
  rw [sub_zero] at hh
  exact hh.congr fun N => sub_eq_iff_eq_add'.mpr (upper_complement E.paths R N).symm

private theorem low_ae {R : ℝ} (hs : 0 ≤ R)
    (h : (R:EReal) < essInf (fun a => M.capacity (component a)) μ)
    (hmenu : Covers P.menu) :
    Tendsto (shortfall P L.mixed.paths R) atTop (𝓝 0) := by
  have he : ∀ᵐ a ∂μ, Tendsto (fun N => L.lower R N a) atTop (𝓝 0) := by
    filter_upwards [ae_essInf_le (μ := μ) (f := fun a => M.capacity (component a))] with a ha
    exact high_probability P hmenu (L.part a).windows hs (h.trans_le ha)
  have hb (N : ℕ) : ∀ᵐ a ∂μ, ‖L.lower R N a‖ ≤ 1 := ae_of_all _ fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg (L.lower_range R N a).1]
    exact (L.lower_range R N a).2
  have hh := tendsto_integral_of_dominated_convergence (f := fun _ : A => (0:ℝ))
    (fun _ => (1:ℝ)) (fun N => (L.lower_measurable R N).aestronglyMeasurable)
    (integrable_const _) hb he
  simpa only [L.lower_average,integral_zero] using hh

include L in
private theorem mixture_ae {R : ℝ} (hs : 0 ≤ R) (hr : (R:EReal) < M.capacity x)
    (hmenu : Covers P.menu) : ∀ᵐ a ∂μ, (R:EReal) ≤ M.capacity (component a) := by
  let I := fun a => if M.capacity (component a) < (R:EReal) then (1:ℝ) else 0
  let G := fun N a => I a * L.lower R N a
  have hm : Measurable I := Measurable.ite
    (measurableSet_lt (L.rate_measurable hmenu) measurable_const) measurable_const measurable_const
  have hgm (N : ℕ) : Measurable (G N) := hm.mul (L.lower_measurable R N)
  have hi (a : A) : 0 ≤ I a ∧ I a ≤ 1 := by unfold I; split <;> norm_num
  have hg (N : ℕ) (a : A) : 0 ≤ G N a ∧ G N a ≤ L.lower R N a :=
    ⟨mul_nonneg (hi a).1 (L.lower_range R N a).1,
      mul_le_of_le_one_left (L.lower_range R N a).1 (hi a).2⟩
  have hbl (N : ℕ) : ∀ᵐ a ∂μ, ‖L.lower R N a‖ ≤ 1 := ae_of_all _ fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg (L.lower_range R N a).1]
    exact (L.lower_range R N a).2
  have hbg (N : ℕ) : ∀ᵐ a ∂μ, ‖G N a‖ ≤ 1 := ae_of_all _ fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hg N a).1]
    exact (hg N a).2.trans (L.lower_range R N a).2
  have he : ∀ᵐ a ∂μ, Tendsto (fun N => G N a) atTop (𝓝 (I a)) := by
    filter_upwards [L.ergodic] with a ha
    by_cases h : M.capacity (component a) < (R:EReal)
    · have ht := high_short (L.part a) hmenu ha h
      simpa only [G,I,h,↓reduceIte,one_mul,Mixture.lower] using ht
    · simp only [G,I,h,↓reduceIte,zero_mul]
      exact tendsto_const_nhds
  have hlim := tendsto_integral_of_dominated_convergence (f := I)
    (fun _ => (1:ℝ)) (fun N => (hgm N).aestronglyMeasurable) (integrable_const _) hbg he
  have hz : Tendsto (fun N => ∫ a, G N a ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (high_probability P hmenu L.mixed.windows hs hr) ?_ ?_
    · exact fun N => integral_nonneg (fun a => (hg N a).1)
    · intro N
      rw [← L.lower_average]
      exact integral_mono ((integrable_const (1:ℝ)).mono' (hgm N).aestronglyMeasurable (hbg N))
        ((integrable_const (1:ℝ)).mono' (L.lower_measurable R N).aestronglyMeasurable (hbl N))
        (fun a => (hg N a).2)
  have hI : Integrable I μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs,abs_of_nonneg (hi a).1]; exact (hi a).2)
  have h0 := (integral_eq_zero_iff_of_nonneg (fun a => (hi a).1) hI).mp
    (tendsto_nhds_unique hlim hz)
  filter_upwards [h0] with a ha
  by_contra! hh
  simp [I,hh] at ha

include L in
/-- The essential infimum formula uses the same protocol for the mixture
and its components. It includes nonatomic measures and infinite rates. -/
theorem Mixture.essential_infimum (hmenu : Covers P.menu) :
    M.capacity x = essInf (fun a => M.capacity (component a)) μ := by
  have h0 : 0 ≤ essInf (fun a => M.capacity (component a)) μ :=
    le_essInf_of_ae_le 0 (ae_of_all _ fun a => capacity_nonnegative _ _)
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,hr,hr'⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hp := EReal.coe_nonneg.mp (h0.trans hr.le)
    exact (not_le_of_gt hr) (le_essInf_of_ae_le _ (mixture_ae L hp hr' hmenu))
  · by_contra! h
    obtain ⟨r,hr,hr'⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hp := EReal.coe_nonneg.mp ((capacity_nonnegative M x).trans hr.le)
    have ht := low_ae L hp hr' hmenu
    have hf := truncation_converse L.mixed.verified L.mixed.crop hp ht
    exact (not_le_of_gt hr) (le_iSup_of_le r (le_iSup_of_le hf le_rfl))

end Delivery
end UniversalDistillation
