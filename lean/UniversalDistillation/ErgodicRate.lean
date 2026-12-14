module

public import UniversalDistillation.CappedConverse

/-!
# Convergence in probability for an ergodic input

A capped-mean upper bound together with the universal lower tail rules
out positive upper-tail mass at every fixed distance above capacity.
No uniform bound on the raw reported rate over N is needed.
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

def upper (T : ∀ N, Run (P.design N)) (R : ℝ) (N : ℕ) :=
  ∑ w, if N*R ≤ ((T N).Y w:ℝ) then (T N).μ w else 0

def sampleRate (T : ∀ N, Run (P.design N)) (N : ℕ) (w : Fin (T N).n) :=
  ((T N).Y w:ℝ)/N

def deviation (T : ∀ N, Run (P.design N)) (D ε : ℝ) (N : ℕ) :=
  ∑ w, if ε ≤ |sampleRate T N w-D| then (T N).μ w else 0

theorem upper_complement (T : ∀ N, Run (P.design N)) (R : ℝ) (N : ℕ) :
    upper T R N + shortfall P T R N = 1 := by
  rw [upper,shortfall,Run.short,← sum_add_distrib]
  refine Eq.trans ?_ (T N).total
  apply sum_congr rfl
  intro w _
  split
  next h => rw [ite_eq_right (not_lt_of_ge h),add_zero]
  next h => rw [ite_eq_left (lt_of_not_ge h),zero_add]

private theorem capped_tail (T : ∀ N, Run (P.design N)) {D R ε : ℝ} {C N : ℕ}
    (hn : 0 < N) (hR : 0 ≤ R) (hr : R ≤ D) (he : 0 < ε) (hc : D+ε ≤ C) :
    R + ε*upper T (D+ε) N ≤ capped T C N + R*shortfall P T R N := by
  have hN := Nat.cast_pos (α := ℝ) |>.mpr hn
  have htot : R = ∑ w, R*(T N).μ w := by rw [← Finset.mul_sum,(T N).total,mul_one]
  conv_lhs => lhs; rw [htot]
  rw [upper,capped,shortfall,Run.short,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hp := (T N).nonneg w
  have hfloor (b : ℝ) (hb : b ≤ C) (hy : N*b ≤ ((T N).Y w:ℝ)) :
      b ≤ (↑(min ((T N).Y w) (N*C)):ℝ)/N := by
    rw [le_div_iff₀' hN,Nat.cast_min,Nat.cast_mul]
    exact le_min hy (mul_le_mul_of_nonneg_left hb hN.le)
  split
  next hu =>
    have hl := mul_le_mul_of_nonneg_left (hfloor _ hc hu) hp
    split <;> linarith only [hl,mul_le_mul_of_nonneg_right hr hp,mul_nonneg hR hp]
  next =>
    split
    next =>
      rw [mul_zero,add_zero,mul_comm R]
      exact le_add_of_nonneg_left (by positivity)
    next hy =>
      have hl := mul_le_mul_of_nonneg_left
        (hfloor R (by linarith only [hr,he,hc]) (le_of_not_gt hy)) hp
      linarith only [hl]

private theorem below_near {x : S} (hmenu : Covers P.menu) (hw : Windows P x T)
    {D : ℝ} (hD : M.capacity x = (D:EReal)) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (shortfall P T (max 0 (D-δ))) atTop (𝓝 0) := by
  by_cases h : D-δ ≤ 0
  · rw [max_eq_left h]
    refine tendsto_const_nhds.congr ?_
    intro N
    unfold shortfall Run.short
    symm
    apply sum_eq_zero
    intro w _
    rw [mul_zero,ite_eq_right (not_lt_of_ge (Nat.cast_nonneg _))]
  · rw [max_eq_right (le_of_not_ge h)]
    apply high_probability P hmenu hw (le_of_not_ge h)
    rw [hD]
    exact EReal.coe_lt_coe (by linarith)

theorem upper_zero {x : S} {V : ∀ N, Verified (T N) (P.clock.s N)}
    (hmenu : Covers P.menu) (hw : Windows P x T) (h : ErgodicInput x V)
    {D : ℝ} (hD : M.capacity x = (D:EReal)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (upper T (D+ε)) atTop (𝓝 0) := by
  have h0 : 0 ≤ D := by
    rw [← EReal.coe_le_coe_iff,← hD]
    exact le_iSup_of_le 0 (le_iSup_of_le (M.fixed_zero x) le_rfl)
  obtain ⟨C,hC⟩ := exists_nat_gt (D+ε)
  have hc : 0 < C := Nat.cast_pos.mp (by linarith only [h0,he,hC] : (0:ℝ) < C)
  rw [tendsto_order]
  constructor
  · intro b hb
    refine Eventually.of_forall ?_
    intro N
    refine hb.trans_le ?_
    unfold upper
    apply sum_nonneg
    intro w _
    split
    · exact (T N).nonneg w
    · exact le_rfl
  intro b hb
  let δ := b*ε/4
  let R := max 0 (D-δ)
  have hd : 0 < δ := by unfold δ; positivity
  have hr : R ≤ D := max_le h0 (by linarith)
  have hR : D-δ ≤ R := le_max_right _ _
  have hl := (below_near hmenu hw hD hd).const_mul R
  rw [mul_zero] at hl
  have hm := capped_converse h hc hD (show D < D+δ by linarith)
  filter_upwards [hm,hl.eventually (eventually_lt_nhds hd),eventually_gt_atTop (0:ℕ)]
    with n hn hlow hp
  have ht := capped_tail T hp (le_max_left 0 (D-δ)) hr he hC.le
  change R*shortfall P T R n < δ at hlow
  change R + ε * upper T (D+ε) n ≤ capped T C n + R * shortfall P T R n at ht
  apply (mul_lt_mul_iff_right₀ he).mp
  have hh : b*ε = 4*δ := by unfold δ; ring
  linarith only [hh,ht,hlow,hn,hR,hd]

theorem ergodic_convergence {x : S} {V : ∀ N, Verified (T N) (P.clock.s N)}
    (hmenu : Covers P.menu) (hw : Windows P x T) (h : ErgodicInput x V)
    {D : ℝ} (hD : M.capacity x = (D:EReal)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (deviation T D ε) atTop (𝓝 0) := by
  have ht := (upper_zero hmenu hw h hD he).add
    (below_near hmenu hw hD (show 0 < ε/2 by positivity))
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · refine Eventually.of_forall ?_
    intro N
    unfold deviation
    apply sum_nonneg
    intro w _
    split
    · exact (T N).nonneg w
    · exact le_rfl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn := Nat.cast_pos (α := ℝ) |>.mpr hN
  rw [deviation,upper,shortfall,Run.short,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hp := (T N).nonneg w
  split
  next hd =>
    by_cases hu : N*(D+ε) ≤ ((T N).Y w:ℝ)
    · rw [ite_eq_left hu]
      split <;> linarith
    have hu' : sampleRate T N w < D+ε := (div_lt_iff₀' hn).mpr (lt_of_not_ge hu)
    have hl : sampleRate T N w < max 0 (D-ε/2) := by
      apply lt_of_lt_of_le _ (le_max_right _ _)
      by_contra! hc
      exact (not_lt_of_ge hd) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    rw [ite_eq_right hu,ite_eq_left ((div_lt_iff₀' hn).mp hl),zero_add]
  next => split_ifs <;> linarith only [hp]

theorem infinite_capacity {x : S} (hmenu : Covers P.menu) (hw : Windows P x T)
    (hD : M.capacity x = ⊤) (R : ℝ) (hr : 0 ≤ R) :
    Tendsto (shortfall P T R) atTop (𝓝 0) :=
  high_probability P hmenu hw hr (by rw [hD]; exact EReal.coe_lt_top _)

end Delivery
end UniversalDistillation
