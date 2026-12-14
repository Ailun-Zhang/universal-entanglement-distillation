module

public import UniversalDistillation.LedgerTelescope

/-!
# A quantitative rate penalty at bounded logarithmic memory

Let the segment length be ⌊α log₂ N⌋, the coherent reserve be at most
C log₂ N and the all-input risk be N⁻ᵝ. Testing the ledger at
s = β log₂ N makes each comparison cost bounded. The conclusions
allow arbitrary positive delivery probability and a sublinear mean
spectral defect along the tested lengths.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Confirmed
open Finset Real Filter Online
open scoped Topology

open Memory

def envelope (α β C : ℝ) := (α^2+β*C)/(α*(α+β))

def separation (α β C R : ℝ) (N : ℕ) :=
  ((width α N:ℝ)/logs N+β)*R -
  (width α N:ℝ)/logs N*(1+C*logs N/N) -
  β*C*(cover α N / ((width α N:ℝ)/logs N))

def remainder (α β : ℝ) (δ : ℕ → ℝ) (N : ℕ) :=
  ((width α N:ℝ)/logs N+β)*(δ N + budget β N/N/log 2) +
  (2/log 2)*cover α N/logs N

/-- A finite comparison at the actual size N. The error on each altered
input appears in the ledger. The nominal risk controls prior failures. -/
structure Test (α β R W p d : ℝ) (N : ℕ) where
  process : Process
  account : Ledger process N (width α N) W (budget β N)
  count : process.steps = segments α N
  start : account.initial ≤ W
  error : process.risk ≤ budget β N
  reliable : p ≤ process.tail (N*R)
  spread : process.terminalCost account.defect ≤ N*d

variable {α β C R W p : ℝ} {δ : ℕ → ℝ} {N : ℕ}

private theorem base_bound (hβ : 0 < β) (hN : 0 < N)
    (hw : 0 < width α N) (hl : 0 < logs N)
    (T : Test α β R W p (δ N) N) (hc : W ≤ C*logs N) :
    (N:ℝ)*logs N * separation α β C R N ≤
    ((width α N:ℝ)+β*logs N)*(N*R)-T.account.base (β*logs N) := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hN
  have hw' := Nat.cast_pos (α := ℝ) |>.mpr hw
  have hi := T.start.trans hc
  have h1 := mul_le_mul_of_nonneg_left hi hw'.le
  have h2 := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (segments α N:ℝ)*(β*logs N) by positivity)
  have h3 : (N:ℝ)*logs N * separation α β C R N =
      ((width α N:ℝ)+β*logs N)*(N*R) -
      ((width α N:ℝ)*(N+C*logs N) + segments α N*(β*logs N*(C*logs N))) := by
    unfold separation cover
    field_simp
    ring
  rw [h3,Ledger.base,T.count]
  linarith only [h1,h2]

private theorem fee_identity (β : ℝ) (hN : 0 < N) :
    2*exp (β*logs N*log 2)/log 2 * budget β N = 2/log 2 := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hN
  have hp := Real.rpow_pos_of_pos hn' β
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h : β*logs N*log 2 = log (N:ℝ)*β := by unfold logs; field_simp
  rw [h,← Real.rpow_def_of_pos hn',budget]
  field_simp

private theorem cost_bound (hβ : 0 < β) (hN : 0 < N) (hl : 0 < logs N)
    (T : Test α β R W p (δ N) N) :
    T.account.cost (β*logs N) ≤ (N:ℝ)*logs N * remainder α β δ N := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hN
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [Ledger.cost,T.count,fee_identity β hN]
  have h := add_le_add T.spread (div_le_div_of_nonneg_right T.error h2.le)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h
    (show 0 ≤ (width α N:ℝ)+β*logs N by positivity)) le_rfl) ?_
  unfold remainder cover
  field_simp
  exact le_of_eq (by ring)

theorem finite_tradeoff (hβ : 0 < β) (hN : 0 < N)
    (hw : 0 < width α N) (hl : 0 < logs N)
    (T : Test α β R W p (δ N) N) (hc : W ≤ C*logs N)
    (hg : 0 < separation α β C R N) (hp : budget β N ≤ p) :
    separation α β C R N*(p-budget β N) ≤ remainder α β δ N := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hN
  have h := base_bound (δ := δ) hβ hN hw hl T hc
  have h0 : 0 ≤ (N:ℝ)*logs N*separation α β C R N := by positivity
  have h1 := sub_le_sub T.reliable T.error
  have h2 := mul_le_mul h h1 (sub_nonneg.mpr hp) (h0.trans h)
  have h3 := (h2.trans (T.account.tail (mul_pos hβ hl).le (h0.trans h))).trans
    (cost_bound (δ := δ) hβ hN hl T)
  rw [mul_assoc ((N:ℝ)*logs N)] at h3
  exact (mul_le_mul_iff_right₀ (mul_pos hn' hl)).mp h3

private theorem scale_zero :
    Tendsto (fun N : ℕ => logs N/N) atTop (𝓝 0) := by
  have hh := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (log 2)
  simp only [one_mul,add_zero,pow_one,Function.comp_def,zero_div] at hh
  exact hh.congr (fun N => by unfold logs; ring)

theorem normalized_limits (hα : 0 < α) (hβ : 0 < β)
    (hδ : Tendsto δ atTop (𝓝 0)) (C R : ℝ) :
    Tendsto (separation α β C R) atTop (𝓝 ((α+β)*R - α - β*C*(1/α))) ∧
    Tendsto (remainder α β δ) atTop (𝓝 0) := by
  have hw := width_limit hα
  have hc := cover_limit hα
  have hs := scale_zero.const_mul C
  simp only [← mul_div_assoc,mul_zero] at hs
  have hh := (budget_zero hβ).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  constructor
  · have h := (((hw.add_const β).mul_const R).sub
      (hw.mul (hs.const_add 1))).sub ((hc.div hw hα.ne').const_mul (β*C))
    simp only [add_zero,mul_one] at h
    exact h
  · have h := ((hw.add_const β).mul (hδ.add (hh.div_const (log 2)))).add
      ((hc.const_mul (2/log 2)).div_atTop logs_grow)
    simp only [zero_div,zero_add,mul_zero] at h
    exact h

/-- A positive probability floor on an infinite subsequence suffices.
All interfaces, including the memory charge and spectral allowance,
refer to the same N in that subsequence. -/
theorem rate_ceiling (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hδ : Tendsto δ atTop (𝓝 0)) (w : ℕ → ℝ)
    (runs : ∃ᶠ N in atTop, w N ≤ C*logs N ∧ Nonempty (Test α β R (w N) p (δ N) N)) :
    R ≤ envelope α β C := by
  by_contra! h
  have hh : 0 < (α+β)*R - α - β*C*(1/α) := by
    unfold envelope at h
    field_simp at h ⊢
    linarith only [h]
  obtain ⟨hx,hy⟩ := normalized_limits hα hβ hδ C R
  have he := (tendsto_const_nhds (x := p) (f := atTop)).sub (budget_zero hβ)
  rw [sub_zero] at he
  have hz := hy.eventually_lt (hx.mul he) (mul_pos hh hp)
  have hc := hx.eventually (eventually_gt_nhds hh)
  have hs := (budget_zero hβ).eventually (eventually_lt_nhds hp)
  obtain ⟨n,⟨hW,⟨T⟩⟩,hn,hw,hl,hg,hp',hbad⟩ := (runs.and_eventually
    ((eventually_gt_atTop (0:ℕ)).and ((width_large hα).and
    ((logs_grow.eventually (eventually_gt_atTop 0)).and
    (hc.and (hs.and hz)))))).exists
  exact (not_le_of_gt hbad) (finite_tradeoff (δ := δ) hβ hn hw hl T hW hg hp'.le)

end Confirmed
end UniversalDistillation
