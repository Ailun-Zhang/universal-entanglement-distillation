module

public import UniversalDistillation.PacketSchedule

/-!
# The cost of grouping and packet verification

Set w=z^(1/4). A complete group contains at least w/2 tiles and
at most one group is short. We charge the whole frame on any incorrect
group match. The bound below vanishes after division by the frame size.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Packet
open Finset Real Filter Online
open scoped Topology

open Delivery Memory

def w (N : ℕ) := root4 (level N)
def excess (β : ℝ) (N : ℕ) := (3*(penalty N:ℝ) + 2*(β+3) + 2)/w N

theorem w_grows : Tendsto w atTop atTop := fourth_grows.comp level_large

theorem penalty_price (N : ℕ) : (length N:ℝ)^3 ≤ 2^(penalty N) := by
  have hp : 0 < length N := schedule.positive N
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow (2:ℝ)]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)

private theorem penalty_bound {N : ℕ} (hl : length N = (level N)^3) (_hw : 1 ≤ w N) :
    (penalty N:ℝ) ≤ (36/log 2)*log (w N) + 1 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn := Nat.one_le_cast (α := ℝ) |>.mpr (show 1 ≤ length N from schedule.positive N)
  have hc := Nat.ceil_lt_add_one
    (div_nonneg (Real.log_nonneg (one_le_pow₀ (n := 3) hn)) hp.le)
  refine hc.le.trans_eq ?_
  have he : w N^4 = level N := root_power N
  rw [hl,Nat.cast_pow,← he,Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem excess_zero {β : ℝ} (hβ : 0 < β) : Tendsto (excess β) atTop (𝓝 0) := by
  have hx := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    w_grows).const_mul (108/log 2)
  have hy := w_grows.const_div_atTop (2*(β+3)+5)
  have hh := hx.add hy
  simp only [Function.comp_def,pow_one,one_mul,add_zero,mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · refine Eventually.of_forall ?_
    intro N
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  filter_upwards [eventual_length,w_grows.eventually (eventually_ge_atTop 1)] with N hN hw
  have hp := penalty_bound hN.1 hw
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 3))
      (le_refl (2*(β+3)))) (le_refl 2)) (zero_le_one.trans hw)) ?_
  exact le_of_eq (by ring)

def Sizes (β : ℝ) (N : ℕ) : Prop :=
  1 ≤ w N ∧ (slots N:ℝ) ≤ w N ∧
  w N^2 ≤ level N ∧ w N ≤ length N ∧
  length N = (level N)^3 ∧
  (needed β N:ℝ) ≤ (β+3)*level N

theorem sizes_eventually {β : ℝ} (hβ : 0 < β) : ∀ᶠ N in atTop, Sizes β N := by
  have hq := (verifier_limit hβ).eventually
    (eventually_lt_nhds (show (1+β)/2 < β+3 by linarith))
  filter_upwards [w_grows.eventually (eventually_ge_atTop 1),eventual_length,hq,
    logs_grow.eventually (eventually_ge_atTop 1)] with N hw hL hq' hl
  have he : w N^4 = level N := root_power N
  have hj : w N^2 ≤ level N := by rw [← he]; exact pow_le_pow_right₀ hw (by decide)
  have hz : w N ≤ (level N:ℝ) := by rw [← he]; simpa using pow_le_pow_right₀ hw (show 1 ≤ (4:ℕ) by decide)
  have hll : w N ≤ (length N:ℝ) := hz.trans (Nat.cast_le.mpr
    (by rw [hL.1]; exact Nat.le_self_pow (by decide) _))
  refine ⟨hw,slot_le hw,hj,hll,hL.1,?_⟩
  exact ((div_lt_iff₀ (zero_lt_one.trans_le hl)).mp hq').le.trans
    (mul_le_mul_of_nonneg_left (level_bounds N hl).1 (by positivity))

variable {N b k : ℕ} {β : ℝ}
  (F : Frame b k (size N) (penalty N) (needed β N))

/-- Positive groups partition the b tiles. Only the last group may
contain fewer than w/2 tiles. -/
def Grouped : Prop :=
  (∀ g, 1 ≤ (F.group g).b) ∧
  ∃ A : Finset (Fin F.G), A.card ≤ 1 ∧
    ∀ g, g ∉ A → w N/2 ≤ (F.group g).b

theorem group_count (hg : Grouped F) (hb : b ≤ length N) (hs : Sizes β N) :
    F.G ≤ length N ∧ (F.G:ℝ)*w N ≤ 3*length N := by
  obtain ⟨hp,A,ha,hg'⟩ := hg
  have hn := sum_le_sum (s := univ) (fun g _ => hp g)
  rw [F.count] at hn
  have hh (g : Fin F.G) :
      w N/2 ≤ (F.group g).b + (if g ∈ A then w N/2 else 0) := by
    split
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    next h => simpa using hg' g h
  have ht := sum_le_sum (s := univ) (fun g _ => hh g)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
    ← Nat.cast_sum,F.count,← sum_filter] at ht
  have hs' : (univ.filter (fun g : Fin F.G => g ∈ A)) = A := by ext g; simp
  rw [hs',sum_const,nsmul_eq_mul] at ht
  have hc := mul_le_of_le_one_left (show 0 ≤ w N/2 from half_pos
    (zero_lt_one.trans_le hs.1) |>.le) (show (A.card:ℝ) ≤ 1 by exact_mod_cast ha)
  refine ⟨le_trans (by simpa using hn) hb,?_⟩
  linarith only [ht,hc,hs.2.2.2.1,(Nat.cast_le.mpr hb : (b:ℝ) ≤ length N)]

/-- The finite deficit estimate at the concrete scales. It retains the
loss from a one-bit tile marker and the mean bad fraction e. The rest
is independent of the particular expert and vanishes with N. -/
theorem site_deficit (hβ : 0 < β) (hs : Sizes β N) (hg : Grouped F)
    (hb : b ≤ length N) (hk : k ≤ slots N) {e : ℝ} (hm : F.marginals e) :
    F.loss / length N ≤ (b:ℝ)/length N*(1+2*k*e) + excess β N := by
  obtain ⟨hG,hG'⟩ := group_count F hg hb hs
  obtain ⟨hw,hk',hw2,hwL,hL,hq⟩ := hs
  have hp := zero_lt_one.trans_le hw
  have hlen : 0 < (length N:ℝ) := hp.trans_le hwL
  have hl1 : 1 ≤ (length N:ℝ) := hw.trans hwL
  have hz : 0 < level N := le_max_left 1 _
  have hB : 0 < size N := pow_pos hz _
  have hB' : 0 < (size N:ℝ) := Nat.cast_pos.mpr hB
  have hb' : (b:ℝ) ≤ length N := Nat.cast_le.mpr hb
  have hwz : w N ≤ level N := (le_self_pow₀ hw (by decide : 2 ≠ (0:ℕ))).trans hw2
  have hkw : (k:ℝ)*w N ≤ level N := (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hk).trans hk') hp.le).trans (by simpa only [sq] using hw2)
  have hzL : (level N:ℝ) ≤ length N := Nat.cast_le.mpr
    (by rw [hL]; exact Nat.le_self_pow (by decide) _)
  have hqk : (2*(needed β N:ℝ)*b*k/(size N:ℝ))*w N ≤ 2*(β+3)*length N := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hB',size,Nat.cast_pow]
    have hq' := mul_le_mul hq hb' (Nat.cast_nonneg _) (by positivity)
    have he := mul_le_mul hq' hkw (by positivity) (by positivity)
    linarith only [he]
  have hz' : (size N:ℝ)*w N ≤ length N := by
    rw [size,hL,Nat.cast_pow,Nat.cast_pow,pow_succ (level N:ℝ) 2]
    exact mul_le_mul_of_nonneg_left hwz (by positivity)
  have herr : b*k*((F.G:ℝ)/2^(penalty N))*w N ≤ length N := by
    refine le_trans ?_ hl1
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_one (by positivity)]
    have he := mul_le_mul (hkw.trans hzL)
      (mul_le_mul hb' (Nat.cast_le.mpr hG) (by positivity) (by positivity))
      (by positivity) (by positivity)
    refine le_trans ?_ (penalty_price N)
    linarith only [he]
  have hgg := mul_le_mul_of_nonneg_right hG' (Nat.cast_nonneg (α := ℝ) (penalty N))
  have he := mul_le_mul_of_nonneg_right (F.expected hB hm) hp.le
  rw [excess,div_mul_eq_mul_div,div_le_iff₀ hlen,add_mul,div_mul_cancel₀ _ hlen.ne']
  rw [div_mul_eq_mul_div]
  have haux : F.loss*w N ≤ b*(1+2*k*e)*w N +
      (3*(penalty N:ℝ)+2*(β+3)+2)*length N := by
    linarith only [hgg,hz',hqk,herr,he]
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  linarith only [haux]

end Packet
end UniversalDistillation
