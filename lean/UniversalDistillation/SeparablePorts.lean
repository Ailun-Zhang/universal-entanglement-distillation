module

public import UniversalDistillation.QuantumInterfaces

/-!
# Common protocols from separable finite-window observations

The space of entire sources need not carry an a priori topology. Each
length supplies a separable metric space of accessible finite windows.
Local error functions can, for example, be evaluated on trace-class
windows with the trace norm. The proof gives one portfolio before any
state, channel, or conditional history is specified.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open TopologicalSpace
variable {S : Type*}

/-- The fixed-code dependence on a window is continuous. A bounded error
effect on trace-class inputs gives the displayed contraction. -/
theorem separable_protocol (M : Task S)
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] [∀ n, SeparableSpace (X n)]
    (window : S → ∀ n, X n)
    (eval : ∀ n k, M.Code n k → X n → ℝ)
    (physical : ∀ n k (c : M.Code n k) x, M.err c x = eval n k c (window x n))
    (contract : ∀ n k (c : M.Code n k) u v,
      dist (eval n k c u) (eval n k c v) ≤ dist u v)
    (F : Schedule) (extra : ℕ → ℕ → ℕ) :
    ∃ P : Portfolio M, P.clock = F ∧ P.extra = extra ∧ Covers P.menu ∧
      ∀ (x : S) (T : ∀ N, Run (P.design N)),
        (LocalExperiments P x T Partition ∨ LocalExperiments P x T Autonomous) →
        ∀ V : ∀ N, Verified (T N) (P.clock.s N),
          (∀ N, 0 < N → CanCrop M x N (V N)) →
          (∀ N, 0 < N → (V N).risk ≤ 1/(N:ℝ)^2) ∧ pLiminf P T = M.capacity x := by
  let _ : TopologicalSpace S := TopologicalSpace.induced window inferInstance
  let _ : SecondCountableTopology S :=
    TopologicalSpace.secondCountableTopology_induced S _ window
  have hw : Continuous window := continuous_induced_dom
  have hc (n k : ℕ) (c : M.Code n k) : Continuous (M.err c) := by
    have hf : LipschitzWith 1 (eval n k c) := LipschitzWith.of_dist_le_mul
      (fun u v => by simpa using contract n k c u v)
    rw [funext (physical n k c)]
    exact hf.continuous.comp ((continuous_apply n).comp hw)
  obtain ⟨menu,hmenu⟩ := common_menu M hc
  let P : Portfolio M := ⟨F,menu,extra⟩
  refine ⟨P,rfl,rfl,hmenu,?_⟩
  intro x T ho V htr
  refine ⟨fun N hn => all_input_bound N hn (V N),?_⟩
  rcases ho with hs | ha
  · exact stationary_capacity hmenu hs V htr
  · exact adaptive_capacity hmenu ha V htr

/-- Fixed-code continuity also follows when any fixed finite strategy
can be approximated locally and uniformly by continuous readouts on the
same source neighborhood. This covers finite lists of accessible port
cutoffs with a state-dependent approximation scale. -/
theorem local_approximation_continuous {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (h : ∀ x ε, 0 < ε → ∃ g : X → ℝ, Continuous g ∧
      ∀ᶠ y in 𝓝 x, dist (g y) (f y) < ε) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg,hu⟩ := h x (ε/3) (by positivity)
  have ht := Metric.tendsto_nhds.mp (hg.tendsto x) (ε/3) (by positivity)
  have hx := hu.self_of_nhds
  filter_upwards [hu,ht] with y hy hy'
  have h₁ := dist_triangle (f y) (g y) (f x)
  have h₂ := dist_triangle (g y) (g x) (f x)
  rw [dist_comm (f y) (g y)] at h₁
  linarith only [h₁,h₂,hx,hy,hy']

end Delivery
end UniversalDistillation
