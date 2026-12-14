module

public import UniversalDistillation.SlowCharge

/-!
# Mixed library with a finite direct target

Even slots offer the fast receiver. Slot 2j+1 contains general expert j
once its footprint and tile sizes fit. The same exploration rule and
width cap apply to both classes. The direct target pays the pilot,
the closing and opening registers and the incomplete final packet.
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
variable (A : Growth)

theorem Growth.goal_bound {β : ℝ} (hβ : 0 < β) {N : ℕ} (hs : A.admissible β N) :
    1-(A.directGoal β N : ℝ)/A.frame N ≤ 176/(A.frame N:ℝ) + A.toll β N 1 := by
  have hn := hs.1
  have hf := Nat.cast_pos (α := ℝ) |>.mpr (A.frame_pos N)
  have hl := Nat.cast_pos (α := ℝ) |>.mpr (A.packet_pos N)
  have hz : 0 < (level N:ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
  have hg := Nat.cast_pos (α := ℝ) |>.mpr (A.positive N)
  have hq : (A.fastQ β N:ℝ) ≤ (β+3)*level N := by
    have hh := A.register_bound β hn
    exact (Nat.cast_le.mpr (hh.1.trans hh.2)).trans hs.2.1.2.2.2.2.2
  have hL : (A.packet N:ℝ) = level N*(A.g N:ℝ) := by rw [hs.2.2.1,Nat.cast_mul]
  have hB : (A.frame N:ℝ) = level N*(A.packet N:ℝ) := by rw [hs.2.2.2.1,Nat.cast_mul]
  have hcost : (A.fastCount N:ℝ)*(2*A.fastQ β N) ≤ A.frame N*(2*(β+3)/A.g N) := by
    have h1 : (A.fastCount N:ℝ)*A.packet N ≤ A.frame N := by
      exact_mod_cast (Nat.div_mul_le_self (A.frame N-176) (A.packet N)).trans (Nat.sub_le _ _)
    rw [hL] at h1
    have h2 := mul_le_mul_of_nonneg_left hq
      (show 0 ≤ 2*(A.fastCount N:ℝ)*A.g N by positivity)
    rw [← mul_div_assoc,le_div_iff₀ hg]
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*(β+3) by positivity)]
  have htarget : A.frame N ≤ 176+A.directGoal β N+
      A.packet N+A.fastCount N*(2*A.fastQ β N) := by
    have h := Nat.lt_div_mul_add (a := A.frame N-176) (A.packet_pos N)
    have he := Nat.mul_le_mul_left (A.fastCount N)
      (show A.packet N ≤ (A.packet N-2*A.fastQ β N)+2*A.fastQ β N by omega)
    rw [Nat.mul_add] at he
    change A.frame N-176 < A.fastCount N*A.packet N + A.packet N at h
    unfold Growth.directGoal
    omega
  have ht := Nat.cast_le (α := ℝ) |>.mpr htarget
  push_cast at ht
  have heq : (A.packet N:ℝ) = A.frame N*(1/(level N:ℝ)) := by rw [hB]; field_simp
  unfold Growth.toll
  push_cast
  rw [mul_one]
  apply (mul_le_mul_iff_right₀ hf).mp
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hf.ne',mul_add,mul_div_cancel₀ _ hf.ne',mul_add]
  linarith only [ht,hcost,heq]

theorem Growth.goal_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => 1 - (A.directGoal β N:ℝ)/A.frame N) atTop (𝓝 0) := by
  have h := ((tendsto_natCast_atTop_atTop.comp A.schedule.grow).const_div_atTop 176).add
    (A.toll_zero β 1)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun N => sub_nonneg.mpr
      ((div_le_one (Nat.cast_pos.mpr (A.frame_pos N))).mpr
        (Nat.cast_le.mpr (A.goal_le β N)))
  exact (A.available hβ).mono fun _ hs => A.goal_bound hβ hs

variable {S : Type*} {M : Delivery.Task S} (P : Packet.Library M)

def eligible (N j : ℕ) :=
  (P.menu j).width ≤ arms N ∧ (P.menu j).pairs ≤ arms N ∧ P.footprint j ≤ arms N

instance (N j : ℕ) : Decidable (eligible P N j) := by unfold eligible; infer_instance

def menuCap (N i : ℕ) :=
  if i%2 = 0 then A.frame N else
    if eligible P N (i/2) then (P.menu (i/2)).tiles (A.frame N)*(P.menu (i/2)).pairs else 0

def design (N : ℕ) : Design where
  m := A.schedule.m N
  B := A.frame N
  J := arms N
  γ := explore (A.schedule.m N)
  u := scale (A.schedule.m N)
  cap i := menuCap A P N i.val
  frames := A.schedule.m_pos N
  sites := A.frame_pos N
  arms := arms_pos N
  explore := (explore_range _).1
  limit := (explore_range _).2
  scale := scale_ge _
  ceiling i := by
    unfold menuCap
    split
    · exact Nat.le_mul_of_pos_right _ (arms_pos _)
    next =>
      split
      next h => exact Nat.mul_le_mul (Nat.div_le_self _ _) h.2.1
      next => exact Nat.zero_le _

def admitted (N j : ℕ) := j < slots N ∧ eligible P N j

def slot {N j : ℕ} (h : admitted P N j) : Fin (design A P N).J :=
  ⟨2*j+1,by change 2*j+1 < 2*slots N; have := h.1; omega⟩

theorem admitted_eventually (j : ℕ) : ∀ᶠ N in atTop, admitted P N j := by
  have h : Tendsto arms atTop atTop :=
    tendsto_atTop_mono (fun i => show slots i ≤ arms i from Nat.le_mul_of_pos_left _ (by decide))
      slots_large
  filter_upwards [slots_large.eventually (eventually_gt_atTop j),
    h.eventually (eventually_ge_atTop (P.menu j).width),
    h.eventually (eventually_ge_atTop (P.menu j).pairs),
    h.eventually (eventually_ge_atTop (P.footprint j))] with N h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

theorem cap_eq {N j : ℕ} (h : admitted P N j) :
    (design A P N).rate (slot A P h) =
      (↑((P.menu j).tiles (A.frame N)):ℝ)/A.frame N*(P.menu j).pairs := by
  change (menuCap A P N (2*j+1):ℝ)/A.frame N = _
  rw [menuCap,ite_eq_right (by omega : ¬(2*j+1)%2 = 0),
    show (2*j+1)/2=j by omega,ite_eq_left h.2,Nat.cast_mul]
  ring

end Controller
end UniversalDistillation
