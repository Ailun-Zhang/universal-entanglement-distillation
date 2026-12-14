module

public import UniversalDistillation.MixedMenu

/-!
# A fixed witness code and the cost of switching

The direct mode loses a vanishing fraction of a frame per site.
Even though the number of fast slots grows with N, every fixed witness
enters, and only the output size of that fixed witness enters its toll.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Packet Delivery Memory
variable {S : Type*} {M : Delivery.Task S} (A : Growth) (P : Packet.Library M)

theorem witness (hc : Covers P.menu) {x : S} {r R : ℝ}
    (hf : M.fixed x r) (hR : 0 ≤ R) (hr : R < r)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ j, R < (P.menu j).gross ∧ (P.menu j).gross ≤ r ∧ markerCost (P.menu j) x < δ := by
  have hr' := hR.trans_lt hr
  let ε := δ/(4*r)
  have he : 0 < ε := by unfold ε; positivity
  have hl := tendsto_natCast_atTop_atTop.atTop_mul_const
    (show 0 < r-R by linarith)
  obtain ⟨l,h1,h2,h3,c,hc'⟩ := ((hl.eventually (eventually_gt_atTop 1)).and
    (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (eventually_lt_nhds (show 0 < δ/2 by positivity))).and
      ((eventually_gt_atTop (0:ℕ)).and (hf.2 ε he)))).exists
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr h3
  have hk : 0 < ⌊(l:ℝ)*r⌋₊ := Nat.floor_pos.mpr (by
    linarith only [h1,mul_nonneg hl'.le hR])
  obtain ⟨j,hw,hk',_,hj⟩ := hc x l _ 0 h3 hk c ε hc'
  have hkg : ((P.menu j).pairs:ℝ)/(P.menu j).width ≤ r := by
    rw [hw,hk',div_le_iff₀ hl',mul_comm]
    exact Nat.floor_le (by positivity)
  refine ⟨j,?_,hkg,?_⟩
  · rw [Expert.gross,hw,hk',lt_div_iff₀ hl']
    linarith only [h1,Nat.lt_floor_add_one ((l:ℝ)*r)]
  · have hp : 0 ≤ (P.menu j).error x := (M.bounds _ _).1
    have hs := mul_le_mul_of_nonneg_right hkg hp
    unfold ε at hj
    rw [lt_div_iff₀ (by positivity)] at hj
    have hi : 1/((P.menu j).width:ℝ) < δ/2 := by rw [hw]; exact h2
    have hm : markerCost (P.menu j) x = 1/((P.menu j).width:ℝ) +
        2*((P.menu j).pairs/(P.menu j).width:ℝ)*(P.menu j).error x := by
      unfold markerCost
      ring
    rw [hm]
    linarith only [hs,hj,hi]



theorem cost_limit :
    Tendsto (fun N => (design A P N).cost) atTop (𝓝 0) := by
  have h := charge_zero.comp A.schedule.m_grow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · refine Eventually.of_forall ?_
    intro N
    let D := design A P N
    have hj := Real.log_nonneg (show (1:ℝ) ≤ D.J from Nat.one_le_cast.mpr D.arms)
    have hu : 0 < D.u := by linarith only [D.scale]
    have ha := D.A_pos
    change 0 ≤ D.cost
    unfold Design.cost Design.regret Design.radius
    positivity
  filter_upwards [A.arms_budget] with N hJ
  let m := A.schedule.m N
  have hγ := (explore_range m).1
  have hu : 0 < scale m := by linarith only [scale_ge m]
  have hj : 1 ≤ (arms N:ℝ) := Nat.one_le_cast.mpr (arms_pos N)
  have hj' : (arms N:ℝ) ≤ breadth m := Nat.cast_le.mpr hJ
  have ha : (design A P N).A ≤ amplitude m :=
    mul_le_mul hj' (div_le_div_of_nonneg_right hj' hγ.le)
      (div_nonneg (Nat.cast_nonneg _) hγ.le) (Nat.cast_nonneg _)
  have hl := Real.log_le_log (zero_lt_one.trans_le hj) hj'
  have hb : 0 ≤ amplitude m := by unfold amplitude; positivity
  have h0 := Real.log_nonneg hj
  change ((design A P N).A*(scale m*log (arms N) + m/scale m) +
    (design A P N).A*√(2*m*log (m:ℝ)))/m ≤ charge m
  unfold charge
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul ha (add_le_add (mul_le_mul_of_nonneg_left hl hu.le) le_rfl)
    (add_nonneg (mul_nonneg hu.le h0) (div_nonneg (Nat.cast_nonneg _) hu.le)) hb)
    (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))

def benchmark (j N : ℕ) (d : ℝ) :=
  (design A P N).guarantee N d
    ((↑((P.menu j).tiles (A.frame N)):ℝ)/A.frame N*(P.menu j).pairs)

theorem benchmark_limit (j : ℕ) (d : ℝ) :
    Tendsto (fun N => benchmark A P j N d) atTop (𝓝 ((P.menu j).gross-d)) := by
  have h1 := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub
    (explore_zero.comp A.schedule.m_grow)
  have h2 := ((((P.menu j).shares A.schedule).mul_const ((P.menu j).pairs:ℝ)).sub_const d).sub
    (cost_limit A P)
  have h := A.schedule.cover_one.mul (h1.mul h2)
  have he : 1/((P.menu j).width:ℝ)*(P.menu j).pairs = (P.menu j).gross := by
    unfold Expert.gross
    ring
  simp only [sub_zero,one_mul,he] at h
  exact h

theorem cap_le_one {N j : ℕ} (ha : admitted P N j) (hg : (P.menu j).gross ≤ 1) :
    (design A P N).rate (slot A P ha) ≤ 1 := by
  rw [cap_eq,div_mul_eq_mul_div]
  refine le_trans ?_ hg
  unfold Expert.gross
  have hb := Nat.cast_pos (α := ℝ) |>.mpr (A.frame_pos N)
  have hl := Nat.cast_pos (α := ℝ) |>.mpr (P.menu j).hw
  have hh : (↑((P.menu j).tiles (A.frame N)):ℝ)*(P.menu j).width ≤ A.frame N := by
    exact_mod_cast Nat.div_mul_le_self (A.frame N) (P.menu j).width
  rw [div_le_div_iff₀ hb hl]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (P.menu j).pairs)]

variable {β : ℝ} {T : ∀ N, Run (design A P N)} (Q : ∀ N, Switch (T N))

theorem switch_cost_limit (hβ : 0 < β) (hgoal : ∀ N, (Q N).target = A.directGoal β N) :
    Tendsto (fun N => (Q N).toll N) atTop (𝓝 0) := by
  have h := A.schedule.cover_one.mul ((A.goal_limit hβ).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp A.schedule.m_grow))
  rw [zero_add,mul_zero] at h
  refine h.congr ?_
  intro N
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (A.schedule.m_pos N)
  unfold Switch.toll Switch.foregone Switch.rate
  rw [hgoal]
  change ((A.schedule.m N:ℝ)*A.frame N/N) *
    ((1-(A.directGoal β N:ℝ)/A.frame N)+1/A.schedule.m N) =
    (((A.schedule.m N:ℝ)*(1-(A.directGoal β N:ℝ)/A.frame N)+1)*A.frame N)/N
  rw [div_mul_eq_mul_div,mul_right_comm,mul_add,← mul_div_assoc,mul_one,div_self hm.ne']

end Controller
end UniversalDistillation
