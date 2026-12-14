module

public import UniversalDistillation.ListBudget

/-!
# A deterministic bridge from a reliable tile to the net yield

A candidate is fixed while the block length grows. Its number of data tiles
may depend on the training record. The theorem below bounds the actual
rounded net score on every record meeting two scalar inequalities, without
assuming that the candidate was chosen independently of that record.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace UniversalDistillation
namespace Budget
open Real Finset Masks Filter
open scoped Topology

def riskSchedule (N : ℕ) : ℝ := 1/(N:ℝ)^2

def overhead (N : ℕ) : ℝ :=
  (log (1/riskSchedule N)/log 2 + 1)/N

def payload (N n k h : ℕ) : ℝ :=
  max 0 ((n:ℝ) * k - checks (volume n k h) (riskSchedule N))

lemma risk_pos {N : ℕ} (hn : 0 < N) : 0 < riskSchedule N := by
  unfold riskSchedule
  positivity

lemma risk_le_one {N : ℕ} (hn : 0 < N) : riskSchedule N ≤ 1 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact div_le_self zero_le_one (one_le_pow₀ hn')

theorem overhead_tends_zero : Tendsto overhead atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => log (N:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,pow_one,Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((ht.const_mul 2).div_const (log 2)).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have he : overhead = fun N : ℕ => 2 * (log (N:ℝ)/N) / log 2 + 1/N := by
    funext N
    unfold overhead riskSchedule
    rw [one_div, one_div, inv_inv,log_pow]
    push_cast
    ring
  rw [he]
  simpa using h

/-- For a fixed tile rate, the loss from the list vanishes with the
allowed bad fraction. -/
theorem small_fraction (k : ℕ) {ρ R : ℝ} (h : R < ρ*k) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧ R < ρ*((k:ℝ) - perTile k a) := by
  have ht : Tendsto (fun a => ρ*((k:ℝ)-perTile k a)) (𝓝[>] 0) (𝓝 (ρ*k)) := by
    have hx : Continuous (fun a => ρ*((k:ℝ)-perTile k a)) := by fun_prop
    simpa using (hx.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ 1/2 ∧
      R < ρ*((k:ℝ)-perTile k a) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds
      (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds,
      ht.eventually (eventually_gt_nhds h)] with a ha hb hc
    exact ⟨ha,hb.le,hc⟩
  exact he.exists

theorem payload_bound {N n k h : ℕ} (hN : 0 < N)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hh : (h:ℝ) ≤ n*a) :
    ((n:ℝ)/N) * ((k:ℝ)-perTile k a) - overhead N ≤ payload N n k h/N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hc := rounded_charge k ha ha' hh (risk_pos hN) (risk_le_one hN)
  unfold overhead payload
  rw [div_mul_eq_mul_div,← sub_div]
  exact div_le_div_of_nonneg_right
    (le_trans (by linarith only [hc]) (le_max_right _ _)) hn.le

/-- A length-N code that takes the largest net yield is at least as good
as this envelope for any available candidate. -/
theorem eventual_payload (k : ℕ) (r : ℕ → ℝ) {ρ R : ℝ}
    (hr : Tendsto r atTop (𝓝 ρ)) (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (h : R < ρ*k) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ n h' : ℕ, r N ≤ n/(N:ℝ) → (h':ℝ) ≤ n*a → R < payload N n k h'/N := by
  obtain ⟨a,ha,ha',ht⟩ := small_fraction k h
  have hp : 0 ≤ (k:ℝ)-perTile k a := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hρ hn.le)) (hR.trans_lt ht)
  have hm := (hr.mul_const ((k:ℝ)-perTile k a)).sub overhead_tends_zero
  have he := hm.eventually (eventually_gt_nhds (show R < ρ*((k:ℝ)-perTile k a)-0 by simpa using ht))
  refine ⟨a,ha,ha',?_⟩
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with N hN hN'
  intro n h' hn hh
  apply lt_of_lt_of_le hN
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hn hp) le_rfl).trans
    (payload_bound hN' ha ha' hh)

/-- A nonasymptotic lower bound used to convert a training count to a
fraction of bad data tiles. -/
theorem rate_lower (P : Plan) :
    let c := P.p * (1-exp (-P.θ))
    c / (2*P.q+c) ≤ P.rate := by
  have hp := P.p_pos
  have hq := P.q_pos
  have h : 0 < 1-exp (-P.θ) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos P.tilt))
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos
    (show 0 < 1 + P.p*(1-exp (-P.θ))/(2*P.q) by positivity))
  exact le_of_eq (by field_simp; ring)

/-- The real upper envelope contains all finite-size terms of the allowance.
The first assumption bounds the training score plus the logarithmic penalty.
The second says how many data groups survived. -/
theorem allowance_fraction (P : Plan) (u b : ℕ) {X ξ p a : ℝ}
    (hπ : 0 < ξ*p) (hx : ξ*p ≤ 1) (hX : 0 ≤ X)
    (ha : 0 ≤ a)
    (hs : P.θ*X + log (1/(ξ*p)) ≤
      (u:ℝ)*a * ((P.p*(1-exp (-P.θ)))/(2*P.q+P.p*(1-exp (-P.θ))))) :
    (allowance P (u*b) b X ξ p : ℝ) ≤ (u*b:ℕ)*a := by
  have ht : 0 ≤ P.θ*X + log (1/(ξ*p)) :=
    add_nonneg (mul_nonneg P.tilt.le hX) (Real.log_nonneg ((one_le_div hπ).mpr hx))
  have he := hs.trans (mul_le_mul_of_nonneg_left (rate_lower P) (by positivity))
  have hl := P.rate_pos
  unfold allowance
  apply le_trans (Nat.cast_le.mpr (min_le_right _ _))
  apply le_trans (Nat.floor_le (mul_nonneg (by positivity) ht))
  push_cast
  rw [div_mul_eq_mul_div, div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg b)]

end Budget
end UniversalDistillation
