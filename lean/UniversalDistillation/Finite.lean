module

public import UniversalDistillation.Learning
public import UniversalDistillation.OperatorWinner
public import UniversalDistillation.Yield

/-!
# Main finite-menu error theorem and uniform scalar limit

The hypotheses deliberately isolate the two physics inputs. The marginal
law for each fixed candidate is the one given by the mask experiment and
records that pick the candidate form a submeasure. On a good label the
decoder pays the fresh-hash union bound for the realized list, or aborts.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace UniversalDistillation
open Masks Budget Finset Real Filter
open scoped Topology

/-- The collision estimate after selection. A decoder which runs when
there are insufficient symbols to check would violate the abort clause. -/
def hashGuarantee (K : ℕ) (V η mass err : ℝ) : Prop :=
  if checks V η < K then err ≤ mass * (V * escape K (checks V η)) else err = 0

theorem hashGuarantee.bound {K : ℕ} {V η mass err : ℝ}
    (h : hashGuarantee K V η mass err) (hV : 0 < V) (hη : 0 < η)
    (hm : 0 ≤ mass) : err ≤ η*mass := by
  unfold hashGuarantee at h
  rw [mul_comm η]
  split at h
  · rename_i hk
    exact h.trans (mul_le_mul_of_nonneg_left (hash_payment hV hη hk) hm)
  · exact h.trans_le (mul_nonneg hm hη.le)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable {W : J → Type*} [∀ j, Fintype (W j)]

/-- Unconditional weighted failure at most ξ+η. The number of groups I,
the menu J, and the candidate-dependent virtual label spaces W may be any
finite types. No joint law on the family of possible data labels appears. -/
theorem finite_menu
    (P : J → Plan) (prior : J → ℝ)
    (x : ∀ j, W j → I → ℝ) (μ : ∀ j, W j → ℝ)
    (n B : ∀ j, W j × Mask I → ℕ) (b k : J → ℕ)
    (a e : ∀ j, W j × Mask I → ℝ)
    {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (hp : ∀ j, 0 < prior j) (hs : (∑ j, prior j) ≤ 1)
    (hx : ∀ j v i, x j v i ∈ Set.Icc (0:ℝ) 1)
    (hμ : ∀ j v, 0 ≤ μ j v) (hm : ∀ j, (∑ v, μ j v) ≤ 1)
    (hb : ∀ j, 0 < b j)
    (hN : ∀ j z, B j z ≤ n j z)
    (hfrac : ∀ j z, kept (x j z.1) z.2 = (B j z:ℝ)/b j)
    (ha : ∀ j z, 0 ≤ a j z ∧ a j z ≤ cf (P j) (x j) (μ j) z)
    (hpTotal : pooled a ≤ 1)
    (he : ∀ j z, e j z ≤ a j z)
    (hhash : ∀ j z,
      let h := allowance (P j) (n j z) (b j) (disagreements z.2) ξ (prior j)
      B j z ≤ h →
        hashGuarantee (n j z * k j) (volume (n j z) (k j) h) η (a j z) (e j z)) :
    pooled e ≤ ξ + η := by
  apply selected_allowance prior P n (fun j _ => b j) B
    (fun _ z => disagreements z.2) (fun j => cf (P j) (x j) (μ j)) a e
    hξ hη.le hp hs (fun j _ => hb j) hN ha hpTotal he
  · intro j z hh
    exact (hhash j z hh).bound (zero_lt_one.trans_le (volume_one _ _ _)) hη (ha j z).1
  · intro j
    have h := mixed_mgf (P j) (x j) (μ j) (hx j) (hμ j) (hm j)
    simpa only [score,hfrac] using h

/-- The same deterministic bound controls the supremum over any nonempty
class of input states. -/
theorem uniform_error_limit {State : ℕ → Type*} [∀ N, Nonempty (State N)]
    (H : ∀ N, State N → ℝ)
    (h0 : ∀ N ρ, 0 ≤ H N ρ)
    (hb : ∀ᶠ N in atTop, ∀ ρ, H N ρ ≤ riskSchedule N + riskSchedule N) :
    Tendsto (fun N => ⨆ ρ, H N ρ) atTop (𝓝 0) := by
  have hlim : Tendsto riskSchedule atTop (𝓝 0) := by
    have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    unfold riskSchedule
    simpa only [div_pow,one_pow,zero_pow (by decide : 2 ≠ (0:ℕ))] using ht
  have h2 := hlim.add hlim
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [hb] with N hn
    obtain ⟨ρ⟩ := (inferInstance : Nonempty (State N))
    have hx : BddAbove (Set.range (H N)) := ⟨_,by
      rintro _ ⟨τ,rfl⟩
      exact hn τ⟩
    exact (h0 N ρ).trans (le_ciSup hx ρ)
  · filter_upwards [hb] with N hn
    exact ciSup_le hn

end UniversalDistillation
