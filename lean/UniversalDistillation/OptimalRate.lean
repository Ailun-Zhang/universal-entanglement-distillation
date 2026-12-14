module

public import UniversalDistillation.Verification

/-!
# Universal online rates from finite experiment laws

All rates are suprema in the extended reals. A common menu is chosen
before the state is specified. No ergodic or independence hypothesis
occurs in the lower or upper rate bound. The assumptions on execution are
finite-length conditions and contain no asymptotic performance claim.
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
variable {S : Type*} {M : Task S} {P : Portfolio M}

/-- Probability lower limit of the reported rate. Nonnegative thresholds
suffice because the reported length is a natural number. -/
def pLiminf (P : Portfolio M) (T : ∀ N, Run (P.design N)) : EReal :=
  ⨆ R : ℝ, ⨆ _ : 0 ≤ R ∧ Tendsto (shortfall P T R) atTop (𝓝 0), (R:EReal)

theorem nonnegative_rate (T : ∀ N, Run (P.design N)) : 0 ≤ pLiminf P T := by
  have hz : Tendsto (shortfall P T 0) atTop (𝓝 0) := by
    have he : shortfall P T 0 = fun _ => 0 := by
      funext N
      unfold shortfall Run.short
      apply sum_eq_zero
      intro w _
      rw [mul_zero,ite_eq_right (not_lt_of_ge (Nat.cast_nonneg _))]
    rw [he]
    exact tendsto_const_nhds
  exact le_iSup_of_le 0 (le_iSup_of_le ⟨le_rfl,hz⟩ (by simp))

/-- In the fixed-length direction, both the probability of short delivery
and the unconditional verification error are paid once. -/
theorem truncation_converse {x : S} {T : ∀ N, Run (P.design N)}
    (V : ∀ N, Verified (T N) (P.clock.s N))
    (hc : ∀ N, 0 < N → CanCrop M x N (V N)) {R : ℝ} (hr : 0 ≤ R)
    (h : Tendsto (shortfall P T R) atTop (𝓝 0)) : M.fixed x R := by
  refine ⟨hr,?_⟩
  intro ε hε
  have ht := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).add h
  simp only [div_pow,one_pow,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at ht
  filter_upwards [ht.eventually (eventually_lt_nhds hε),eventually_gt_atTop (0:ℕ)]
    with N hn hN
  obtain ⟨c,hc'⟩ := crop_bound (hc N hN) R
  exact ⟨c,lt_of_le_of_lt (hc'.trans (add_le_add (all_input_bound N hN (V N)) le_rfl)) hn⟩

/-- The core rate equality at a particular input. The first hypothesis
involves the full library. The window, verification and truncation
identities concern single finite experiments. -/
theorem optimal {x : S} {T : ∀ N, Run (P.design N)}
    (hmenu : Covers P.menu) (hw : Windows P x T)
    (V : ∀ N, Verified (T N) (P.clock.s N))
    (hc : ∀ N, 0 < N → CanCrop M x N (V N)) :
    pLiminf P T = M.capacity x := by
  apply le_antisymm
  · refine iSup_le ?_
    intro r
    refine iSup_le ?_
    intro hr
    exact le_iSup_of_le r (le_iSup_of_le (truncation_converse V hc hr.1 hr.2) le_rfl)
  · by_contra! h
    obtain ⟨r,hr,hcap⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have h0 : 0 ≤ r := (EReal.coe_pos.mp ((nonnegative_rate T).trans_lt hr)).le
    have ht := high_probability P hmenu hw h0 hcap
    exact (not_le_of_gt hr) (le_iSup_of_le r (le_iSup_of_le ⟨h0,ht⟩ le_rfl))

/-- A physical realization supplies the laws of the prescribed finite
operations. It is permitted to assign a different path space to every
input state and input length. -/
structure Experiment (P : Portfolio M) (x : S) where
  paths : ∀ N, Run (P.design N)
  verified : ∀ N, Verified (paths N) (P.clock.s N)
  crop : ∀ N, 0 < N → CanCrop M x N (verified N)
  windows : Windows P x paths

/-- A single schedule of finite codes works for all states. The schedule
uses only the fixed task, the frame-size rule and the additional experts.
The statement quantifies over every realization satisfying the operational
identities. It includes the cold-start rule with a single expert. -/
theorem universal (M : Task S) [TopologicalSpace S] [SecondCountableTopology S]
    (hcont : ∀ n k (c : M.Code n k), Continuous (M.err c))
    (F : Schedule) (extra : ℕ → ℕ → ℕ) :
    ∃ P : Portfolio M, P.clock = F ∧ P.extra = extra ∧ Covers P.menu ∧
      ∀ (x : S) (E : Experiment P x),
        (∀ N, 0 < N → (E.verified N).risk ≤ 1/(N:ℝ)^2) ∧
        pLiminf P E.paths = M.capacity x := by
  obtain ⟨menu,hmenu⟩ := common_menu M hcont
  let P : Portfolio M := ⟨F,menu,extra⟩
  refine ⟨P,rfl,rfl,hmenu,?_⟩
  intro x E
  exact ⟨fun N hN => all_input_bound N hN (E.verified N),
    optimal hmenu E.windows E.verified E.crop⟩

/-- An implementation for every prescribed menu discharges the existence
of the finite execution laws. The order of quantifiers puts the one
portfolio outside the family of all stationary inputs. -/
theorem common_protocol (M : Task S) [TopologicalSpace S] [SecondCountableTopology S]
    (hcont : ∀ n k (c : M.Code n k), Continuous (M.err c))
    (F : Schedule) (extra : ℕ → ℕ → ℕ)
    (execute : ∀ (P : Portfolio M) (x : S), Experiment P x) :
    ∃ P : Portfolio M, P.clock = F ∧ P.extra = extra ∧
      ∀ x, (∀ N, 0 < N → ((execute P x).verified N).risk ≤ 1/(N:ℝ)^2) ∧
        pLiminf P (execute P x).paths = M.capacity x := by
  obtain ⟨P,hp,he,_,h⟩ := universal M hcont F extra
  exact ⟨P,hp,he,fun x => h x (execute P x)⟩

end Delivery
end UniversalDistillation
