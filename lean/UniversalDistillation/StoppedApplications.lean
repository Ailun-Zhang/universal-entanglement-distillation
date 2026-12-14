module

public import UniversalDistillation.StoppedRate

/-!
# Two reference experiments for output-count stopping times

Both consequences use the same finite comparison lemma. The clean
source pays one risk allowance at each possible input position. The
stationary test incorporates the exponential bad-run probability into
the deficit and pays one risk allowance for the entire experiment.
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
variable {β κ p η C R : ℝ} {K r δ : ℕ → ℝ}

/-- The released-plus-memory target need not be the actual measurement.
The branch comparison uses its overlap, positivity under replacement,
and the input Schmidt budget. The outgoing memory rank cancels. -/
theorem aligned_target {p q fail joint l y prior nextRank half : ℝ}
    (dom : p*exp ((half-nextRank-l)*log 2) ≤ joint)
    (cut : joint ≤ q*exp ((prior-y-nextRank)*log 2))
    (barrier : q ≤ 2*fail) :
    p * exp (-(l+prior-half-y)*log 2) ≤ 2*fail := by
  refine le_trans ?_ barrier
  apply (mul_le_mul_iff_left₀ (exp_pos ((prior-y-nextRank)*log 2))).mp
  rw [mul_assoc,← exp_add]
  have he : -(l+prior-half-y)*log 2 + (prior-y-nextRank)*log 2 =
      (half-nextRank-l)*log 2 := by ring
  rw [he]
  exact dom.trans cut

theorem clean_stream (hβ : 0 < β) (hp : 0 < p) (hC : 0 ≤ C) (hR : 0 < R)
    (hk : Tendsto (fun N => K N/logs N) atTop (𝓝 C))
    (hr : Tendsto (fun N => r N/N) atTop (𝓝 R))
    (hd : Tendsto δ atTop (𝓝 0))
    (runs : ∃ᶠ N in atTop, 0 ≤ K N ∧ ∃ P : Paths N (K N) (r N),
      p ≤ P.mass ∧ P.spectral ≤ δ N*logs N*P.visits ∧
        Nonempty (Comparisons P 0 (N+1) (budget β N) 1)) :
    R ≤ C/(C+β) := by
  have h := rate_ceiling (A := 4) hβ (le_refl (0:ℝ)) hp (by norm_num) hC hR hk hr hd
  rw [add_zero,one_mul] at h
  apply h
  intro he
  obtain ⟨n,⟨hn,P,hm,hs,⟨Q⟩⟩,hN,hbad⟩ :=
    (runs.and_eventually ((eventually_gt_atTop (0:ℕ)).and he)).exists
  apply hbad
  refine ⟨hn,P,hm,hs,(suffix_cost Q).trans ?_⟩
  have h0 := Nat.cast_pos (α := ℝ) |>.mpr hN
  have h1 := Nat.one_le_cast (α := ℝ) |>.mpr hN
  rw [Real.rpow_sub h0,Real.rpow_one,budget]
  field_simp
  linarith

theorem stationary_stream (hβ : 0 < β) (hκ : 0 ≤ κ) (hη : 0 < η)
    (hp : 0 < p) (hC : 0 ≤ C) (hR : 0 < R)
    (hk : Tendsto (fun N => K N/logs N) atTop (𝓝 C))
    (hr : Tendsto (fun N => r N/N) atTop (𝓝 R))
    (hd : Tendsto δ atTop (𝓝 0))
    (runs : ∃ᶠ N in atTop, 0 ≤ K N ∧ ∃ P : Paths N (K N) (r N),
      p ≤ P.mass ∧ P.spectral ≤ δ N*logs N*P.visits ∧
        Nonempty (Comparisons P κ 1 (budget β N) η)) :
    R ≤ (1+κ)*C/(C+1+β) := by
  rw [add_assoc]
  refine rate_ceiling (A := 2/η) (by positivity) hκ hp (by positivity) hC hR hk hr hd ?_
  refine runs.mono ?_
  rintro n ⟨hn,P,hm,hs,⟨Q⟩⟩
  refine ⟨hn,P,hm,hs,(stationary_cost hη Q).trans_eq ?_⟩
  rw [show (1:ℝ)-(1+β) = -β by ring,Real.rpow_neg (by positivity),budget]
  ring

end Stops
end UniversalDistillation
