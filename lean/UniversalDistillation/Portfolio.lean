module

public import UniversalDistillation.FramePerformance

/-!
# One deterministic menu schedule for all inputs

Number the arms from zero. Odd slots contain progressively admitted
fixed experts. Even slots can contain any additional verified designs
obeying the output cap. When m=1 the only available arm is slot zero.
The statistical experiment can depend on the source. The schedule and
the rule for choosing the next arm are common to all sources.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open Budget
variable {S : Type*} {M : Task S}

structure Portfolio (M : Task S) where
  clock : Schedule
  menu : ℕ → Expert M
  extra : ℕ → ℕ → ℕ

variable (P : Portfolio M)

def Portfolio.ready (N j : ℕ) : Prop :=
  (P.menu j).width ≤ P.clock.B N ∧ (P.menu j).pairs ≤ breadth (P.clock.m N)

instance (N j : ℕ) : Decidable (P.ready N j) := by
  unfold Portfolio.ready
  infer_instance

def Portfolio.ceiling (N i : ℕ) :=
  if i % 2 = 0 then min (P.extra N (i/2)) (P.clock.B N*breadth (P.clock.m N)) else
    if P.ready N (i/2) then (P.menu (i/2)).capacity (P.clock.B N) (P.clock.s N) else 0

def Portfolio.design (N : ℕ) : Design where
  m := P.clock.m N
  B := P.clock.B N
  J := breadth (P.clock.m N)
  γ := explore (P.clock.m N)
  u := scale (P.clock.m N)
  cap i := P.ceiling N i.val
  frames := P.clock.m_pos N
  sites := P.clock.positive N
  arms := le_max_left 1 _
  explore := (explore_range _).1
  limit := (explore_range _).2
  scale := scale_ge _
  ceiling i := by
    unfold Portfolio.ceiling
    split
    · exact min_le_right _ _
    next =>
      split
      next h => exact (Expert.cap_le _ _ _).trans (Nat.mul_le_mul_left _ h.2)
      next => exact Nat.zero_le _

def Portfolio.active (N j : ℕ) := 2*j+1 < (P.design N).J ∧ P.ready N j

def Portfolio.slot {N j : ℕ} (h : P.active N j) : Fin (P.design N).J := ⟨2*j+1,h.1⟩

theorem Portfolio.eventual (j : ℕ) : ∀ᶠ N in atTop, P.active N j := by
  have hm := widths_grow.comp P.clock.m_grow
  filter_upwards [hm.eventually (eventually_gt_atTop (2*j+1)),
    P.clock.grow.eventually (eventually_ge_atTop (P.menu j).width),
    hm.eventually (eventually_ge_atTop (P.menu j).pairs)] with N hJ hB hK
  exact ⟨hJ,hB,hK⟩

theorem Portfolio.slot_rate {N j : ℕ} (ha : P.active N j) :
    (P.design N).rate (P.slot ha) = (P.menu j).perSite (P.clock.B N) (P.clock.s N) := by
  change (P.ceiling N (2*j+1):ℝ) / P.clock.B N = _
  rw [Portfolio.ceiling,ite_eq_right (by omega : ¬(2*j+1)%2=0),
    show (2*j+1)/2 = j by omega,ite_eq_left ha.2]
  rfl

def Portfolio.lower (j N : ℕ) (e : ℝ) :=
  (P.design N).guarantee N e ((P.menu j).floorRate (P.clock.B N) (P.clock.s N))

theorem Portfolio.lower_limit (j : ℕ) (e : ℝ) :
    Tendsto (fun N => P.lower j N e) atTop (𝓝 ((P.menu j).net-e)) := by
  have hγ := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub
    (explore_zero.comp P.clock.m_grow)
  have hs := (((P.menu j).rate_limit P.clock).sub_const e).sub
    (charge_zero.comp P.clock.m_grow)
  have hh := P.clock.cover_one.mul (hγ.mul hs)
  simp only [sub_zero,one_mul] at hh
  exact hh

theorem Portfolio.lower_le {N j : ℕ} (ha : P.active N j) (e : ℝ) :
    P.lower j N e ≤ (P.design N).guarantee N e ((P.design N).rate (P.slot ha)) := by
  rw [P.slot_rate]
  unfold Portfolio.lower Design.guarantee
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (P.design N).limit)
  exact sub_le_sub
    (sub_le_sub ((P.menu j).floor_bound (P.clock.B N) (P.clock.s N)) (le_refl e))
    (le_refl (P.design N).cost)

/-- Each commissioned frame code induces its own distribution over virtual
tile labels. The averaged one-tile marginals are the point where equal
windows enter. The gap is an unnormalized conditional first moment. -/
def Windows (s : S) (T : ∀ N, Run (P.design N)) : Prop :=
  ∀ (N j : ℕ) (ha : P.active N j), ∀ t, t < P.clock.m N →
    ∃ W : Frame (P.menu j) (P.clock.B N) (P.clock.s N) (T N).n,
      (∀ i, (T N).gap t i (P.slot ha) = W.meanGap i) ∧
      (∀ d, W.marginal d ≤ (P.menu j).error s)

/-- The deficit estimate used in the finite comparator follows from
single-tile marginals, even with arbitrary dependence within the frame. -/
theorem window_bound {s : S} {T : ∀ N, Run (P.design N)}
    (h : Windows P s T) {N j : ℕ} (ha : P.active N j) (t : ℕ) (ht : t < (P.design N).m) :
    (∑ i, (T N).gap t i (P.slot ha)) ≤ (P.menu j).gross *
      ((P.menu j).error s / fraction (P.menu j).q + P.clock.η N) := by
  obtain ⟨W,he,hm⟩ := h N j ha t ht
  rw [sum_congr rfl (fun i _ => he i)]
  have hb : 0 < (P.menu j).tiles (P.clock.B N) :=
    (Nat.le_div_iff_mul_le (P.menu j).hw).mpr (by simpa using ha.2.1)
  exact W.deficit_bound hb (P.clock.positive N) (M.bounds _ _).1 hm

def shortfall (T : ∀ N, Run (P.design N)) (R : ℝ) (N : ℕ) := (T N).short N R

theorem short_nonnegative (T : ∀ N, Run (P.design N)) (R : ℝ) (N : ℕ) :
    0 ≤ shortfall P T R N := by
  unfold shortfall Run.short
  apply sum_nonneg
  intro w _
  split
  · exact (T N).nonneg w
  · exact le_rfl

/-- Take an arbitrary comparison rate strictly below a known-source
fixed-length rate. For every probability tolerance, take a single expert
first. Only then let N grow. -/
theorem high_probability (hc : Covers P.menu) {s : S} {T : ∀ N, Run (P.design N)}
    (hw : Windows P s T) {R : ℝ} (hr : 0 ≤ R) (hR : (R:EReal) < M.capacity s) :
    Tendsto (shortfall P T R) atTop (𝓝 0) := by
  obtain ⟨r,hf,hr'⟩ := M.below_capacity hR
  let e := (r-R)/4
  have he : 0 < e := by unfold e; linarith
  have h1 : R+2*e < r := by unfold e; linarith
  have h2 : 0 ≤ R+2*e := by positivity
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall (fun N => hb.trans_le (short_nonnegative P T R N)),?_⟩
  intro d hd
  obtain ⟨j,hnet,hloss⟩ := fixed_expert hc hf h2 h1
    (show 0 < d*e/2 by positivity)
  have hcost := (((P.clock.η_zero.const_add
    ((P.menu j).error s / fraction (P.menu j).q)).const_mul (P.menu j).gross).div_const e)
  have hrate := (P.lower_limit j e).eventually
    (eventually_gt_nhds (show R < (P.menu j).net-e by linarith))
  have hbound := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp P.clock.m_grow).add hcost
  simp only [add_zero,zero_add] at hbound
  have hsmall := hbound.eventually (eventually_lt_nhds
    (show (P.menu j).gross*((P.menu j).error s / fraction (P.menu j).q)/e < d by
      rw [div_lt_iff₀ he]; linarith only [hloss,mul_pos hd he]))
  filter_upwards [P.eventual j,hrate,hsmall,eventually_gt_atTop (0:ℕ)]
    with N ha hg hv hn
  exact lt_of_le_of_lt ((T N).comparator (P.slot ha) hn he (window_bound P hw ha)
    (hg.le.trans (P.lower_le ha e))) hv

end Delivery
end UniversalDistillation
