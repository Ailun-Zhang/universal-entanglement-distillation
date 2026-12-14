module

public import UniversalDistillation.NetRate

/-!
# From a fixed comparison code to a vanishing shortfall probability

Only the training records form a common sample space. For each tolerance a
different reference tile may enter the finite menu. The tile is held fixed
before the length tends to infinity. The comparison hypothesis spells out
the required mean, data count, and net selection conditions.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace UniversalDistillation
namespace Learning
open Real Finset Masks Budget Filter
open scoped Topology

def sensitivity : ℝ := 1-exp (-1)

lemma sensitivity_pos : 0 < sensitivity :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

def cutoff (P : Plan) (m : ℕ) (a : ℝ) : ℝ :=
  m * P.p * a * sensitivity / 8

lemma cutoff_pos (P : Plan) {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    0 < cutoff P m a := by
  have hp := P.p_pos
  have hc := sensitivity_pos
  unfold cutoff
  positivity

/-- The factors of 8 leave slack for the prior and a random data count.
This uses neither a limit of the winning candidate nor any independence
between a candidate's training error and the number of data groups. -/
theorem small_allowance (P : Plan) (hθ : P.θ = 1) {m u : ℕ} (b : ℕ)
    {ξ w a X : ℝ} (ha : 0 < a) (hw : 0 < ξ*w) (hw' : ξ*w ≤ 1)
    (hlog : log (1/(ξ*w)) ≤ cutoff P m a) (hu : m ≤ 2*u)
    (hX : 0 ≤ X) (htrain : X ≤ cutoff P m a) :
    (allowance P (u*b) b X ξ w : ℝ) ≤ (u*b:ℕ)*a := by
  apply allowance_fraction P u b hw hw' hX ha.le
  rw [hθ,one_mul]
  have hp := P.p_pos
  have hq := P.q_pos
  have hc := sensitivity_pos
  have h1 : sensitivity ≤ 1 := sub_le_self _ (exp_pos _).le
  have hd : 2*P.q + P.p*sensitivity ≤ 2 := by
    linarith only [P.pq,hp,mul_le_mul_of_nonneg_left h1 hp.le]
  have h2 : P.p*sensitivity/2 ≤ P.p*sensitivity/(2*P.q+P.p*sensitivity) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hd
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (show 0 ≤ u*a by positivity))
  have hu' : (m:ℝ) ≤ 2*u := by exact_mod_cast hu
  have h3 := mul_le_mul_of_nonneg_right hu'
    (show 0 ≤ P.p*a*sensitivity by positivity)
  unfold cutoff at hlog htrain
  linarith only [h3,hlog,htrain]

variable {T : ℕ → Type*} [∀ N, Fintype (T N)]

def shortfall (μ Y : ∀ N, T N → ℝ) (R : ℝ) (N : ℕ) :=
  ∑ t, if Y N t / N < R then μ N t else 0

/-- For every sufficiently large N there is a fixed candidate with
payload k per tile and an allowance determined by its own training count.
The event on data counts is charged separately. The net selection hypothesis
states only that the winning score dominates this candidate's actual score. -/
def comparator (μ Y : ∀ N, T N → ℝ) (R δ : ℝ) : Prop :=
  ∃ (k : ℕ) (a ρ w : ℝ) (r : ℕ → ℝ),
    0 < a ∧ a ≤ 1/2 ∧ 0 ≤ ρ ∧ R < ρ*((k:ℝ)-perTile k a) ∧
    0 < w ∧ w ≤ 1 ∧ Tendsto r atTop (𝓝 ρ) ∧
    ∀ᶠ N : ℕ in atTop,
    ∃ (P : Plan) (m b : ℕ) (u : T N → ℕ) (X : T N → ℝ),
      P.θ = 1 ∧ 0 < m ∧
      log (1/(riskSchedule N*w)) ≤ cutoff P m a ∧
      (∀ t, 0 ≤ X t) ∧
      (∑ t, μ N t * X t) ≤ δ * cutoff P m a ∧
      (∑ t, if 2*u t < m ∨ ((u t*b:ℕ):ℝ)/N < r N then μ N t else 0) ≤ δ ∧
      (∀ t, payload N (u t*b) k
        (allowance P (u t*b) b (X t) (riskSchedule N) w) ≤ Y N t)

/-- Quantifier order: take a comparison code for each tolerance, then
pass to large N. The comparison code need not be the one selected. -/
theorem high_probability (μ Y : ∀ N, T N → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hμ : ∀ N t, 0 ≤ μ N t)
    (hc : ∀ δ > 0, comparator μ Y R δ) :
    Tendsto (shortfall μ Y R) atTop (𝓝 0) := by
  have hpos (N : ℕ) : 0 ≤ shortfall μ Y R N := by
    unfold shortfall
    apply sum_nonneg
    intro t _
    split
    · exact hμ N t
    · exact le_rfl
  rw [tendsto_order]
  constructor
  · intro b hb
    exact Eventually.of_forall (fun N => hb.trans_le (hpos N))
  intro d hd
  obtain ⟨k,a,ρ,w,r,ha,ha',hρ,hmargin,hw,hw',hr,hcand⟩ := hc (d/3) (by positivity)
  have hk : 0 ≤ (k:ℝ)-perTile k a := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hρ hn.le)) (hR.trans_lt hmargin)
  have hconv := (hr.mul_const ((k:ℝ)-perTile k a)).sub overhead_tends_zero
  have hlarge := hconv.eventually
    (eventually_gt_nhds (show R < ρ*((k:ℝ)-perTile k a)-0 by simpa using hmargin))
  filter_upwards [hcand,hlarge,eventually_gt_atTop (0:ℕ)] with N hcN hrate hN
  obtain ⟨P,m,b,u,X,hθ,hm,hlog,hX,hmean,hdata,hsel⟩ := hcN
  have hc0 := cutoff_pos P hm ha
  let bad := fun t => 2*u t < m ∨ ((u t*b:ℕ):ℝ)/N < r N
  have htrain : (∑ t, if cutoff P m a < X t then μ N t else 0) ≤ d/3 := by
    rw [← mul_le_mul_iff_left₀ hc0,sum_mul]
    apply le_trans _ hmean
    apply sum_le_sum
    intro t _
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_left h.le (hμ N t)
    · rw [zero_mul]
      exact mul_nonneg (hμ N t) (hX t)
  have hpass (t : T N) (hx : X t ≤ cutoff P m a) (hu : ¬bad t) : R < Y N t/N := by
    have hu' := not_or.mp hu
    have hwN := mul_pos (risk_pos hN) hw
    have hwN' := (mul_le_of_le_one_right (risk_pos hN).le hw').trans (risk_le_one hN)
    have hf := small_allowance P hθ b ha hwN hwN' hlog (le_of_not_gt hu'.1) (hX t) hx
    apply lt_of_lt_of_le hrate
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (le_of_not_gt hu'.2) hk) le_rfl) ?_
    exact (payload_bound hN ha ha' hf).trans
      (div_le_div_of_nonneg_right (hsel t) (Nat.cast_nonneg _))
  have htotal : shortfall μ Y R N ≤ d/3 + d/3 := by
    apply le_trans _ (add_le_add htrain hdata)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t _
    by_cases hbad : 2*u t < m ∨ ((u t*b:ℕ):ℝ)/N < r N
    · rw [ite_eq_left hbad]
      split_ifs <;> linarith only [hμ N t]
    · rw [ite_eq_right hbad,add_zero]
      by_cases hx : cutoff P m a < X t
      · rw [ite_eq_left hx]
        split
        · exact le_rfl
        · exact hμ N t
      · rw [ite_eq_right hx,ite_eq_right (not_lt_of_ge (hpass t (le_of_not_gt hx) hbad).le)]
  linarith only [htotal,hd]

end Learning
end UniversalDistillation
