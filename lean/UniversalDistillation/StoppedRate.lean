module

public import UniversalDistillation.StoppedPrice

/-!
# Sharp rate bound at output-count cuts

Write K for the maximum burst length at one completed cut, chosen as
w+1 when the processor can be cut at each release. Suppose K/log₂ N
tends to C and the mean excess of log rank over half Rényi entropy
is o(log N) per completed cut. A positive threshold probability on an
infinite subsequence is enough.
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
variable {α β κ p A C R : ℝ} {K r δ : ℕ → ℝ}

private theorem logarithm_small :
    Tendsto (fun N : ℕ => logs N/N) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (log 2)
  simp only [one_mul,add_zero,pow_one,Function.comp_def,zero_div] at h
  exact h.congr (fun N => by unfold logs; ring)

def penalty (α t A p : ℝ) (N : ℕ) := A/(p*log 2)*(1/(N:ℝ)^(α-t))

private theorem finite_scale {N : ℕ} {t a u d : ℝ}
    (P : Paths N a u) (hn : 0 < N) (hl : 0 < logs N)
    (hk : 0 ≤ a) (hκ : 0 ≤ κ) (hp : 0 < p) (hA : 0 < A)
    (hm : p ≤ P.mass) (ht : d ≤ t)
    (he : P.spectral ≤ d*logs N*P.visits)
    (hc : P.cost κ ≤ A*(N:ℝ)^(1-α)) :
    (u/N-a/N)*(t-d) ≤ (a/logs N)*(1+κ-u/N+a/N+penalty α t A p N) := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  let X := (N:ℝ)*penalty α t A p N
  have hx : 0 ≤ X := by unfold X penalty; positivity
  have h1 : exp (t*logs N*log 2) * P.cost κ ≤ X*(p*log 2) := by
    refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans_eq ?_
    have hlog : t*logs N*log 2 = log (N:ℝ)*t := by unfold logs; field_simp
    have hpw : (N:ℝ)^t * (N:ℝ)^(1-α) = (N:ℝ)/(N:ℝ)^(α-t) := by
      rw [← Real.rpow_add hn',show t+(1-α)=1-(α-t) by ring,Real.rpow_sub hn',Real.rpow_one]
    rw [hlog,← Real.rpow_def_of_pos hn',mul_left_comm,hpw]
    unfold X penalty
    field_simp
  have h := stopped_finite hk hκ hp hm (mul_le_mul_of_nonneg_right ht hl.le) hx he h1
  unfold X at h
  field_simp
  linarith only [h]

/-- The variable α can be β for a sum over N+1 suffix tests, or 1+β
for a single stationary reference. -/
theorem rate_ceiling (hα : 0 < α) (hκ : 0 ≤ κ) (hp : 0 < p) (hA : 0 < A)
    (hC : 0 ≤ C) (hR : 0 < R)
    (hk : Tendsto (fun N => K N/logs N) atTop (𝓝 C))
    (hr : Tendsto (fun N => r N/N) atTop (𝓝 R))
    (hd : Tendsto δ atTop (𝓝 0))
    (runs : ∃ᶠ N in atTop, 0 ≤ K N ∧ ∃ P : Paths N (K N) (r N),
      p ≤ P.mass ∧ P.spectral ≤ δ N*logs N*P.visits ∧ P.cost κ ≤ A*(N:ℝ)^(1-α)) :
    R ≤ (1+κ)*C/(C+α) := by
  have hk0 : Tendsto (fun N => K N/N) atTop (𝓝 0) := by
    have h := hk.mul logarithm_small
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [logs_grow.eventually (eventually_gt_atTop 0)] with N hl
    rw [← mul_div_assoc,div_mul_cancel₀ _ hl.ne']
  have ht (t : ℝ) (ht : 0 < t) (ht' : t < α) : R*t ≤ C*(1+κ-R) := by
    have hz : Tendsto (penalty α t A p) atTop (𝓝 0) := by
      have h := (((tendsto_rpow_atTop (sub_pos.mpr ht')).comp
        tendsto_natCast_atTop_atTop).const_div_atTop 1).const_mul (A/(p*log 2))
      rw [mul_zero] at h
      exact h
    have hl := (hr.sub hk0).mul ((tendsto_const_nhds (x := t)).sub hd)
    have hu := hk.mul ((((tendsto_const_nhds (x := 1+κ)).sub hr).add hk0).add hz)
    simp only [sub_zero,add_zero] at hl hu
    by_contra! hbad
    have hv := hu.eventually_lt hl hbad
    obtain ⟨n,⟨hn,⟨P,hp',he,hc⟩⟩,hpos,hlog,hsmall,hfalse⟩ :=
      (runs.and_eventually ((eventually_gt_atTop (0:ℕ)).and
        ((logs_grow.eventually (eventually_gt_atTop 0)).and
          ((hd.eventually (eventually_lt_nhds ht)).and hv)))).exists
    exact (not_le_of_gt hfalse)
      (finite_scale P hpos hlog hn hκ hp hA hp' hsmall.le he hc)
  rw [le_div_iff₀ (by positivity)]
  by_contra! hbad
  let b := C*(1+κ-R)/R
  have hb : b < α := (div_lt_iff₀ hR).mpr (by linarith only [hbad])
  have hh := max_lt hα hb
  let t := (α+max 0 b)/2
  have ht0 : 0 < t := by unfold t; linarith only [hα,le_max_left 0 b]
  have ht1 : t < α := by unfold t; linarith only [hh]
  have ht2 : b < t := by unfold t; linarith only [hh,le_max_right 0 b]
  have hr' := (div_lt_iff₀ hR).mp ht2
  linarith only [hr',ht t ht0 ht1]

end Stops
end UniversalDistillation
