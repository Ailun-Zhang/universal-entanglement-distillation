module

public import UniversalDistillation.Frames

/-!
# The net delivery of a fixed tile expert

The expert corrects up to ⌊bτ⌋ bad tiles and then reserves s pairs for
a final verification. The ceiling in the list charge costs less than one
additional pair per frame. All estimates hold at integer frame lengths.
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
variable {S : Type*} {M : Task S} (E : Expert M)

def Expert.tiles (B : ℕ) := B/E.width
def Expert.cutoff (B : ℕ) := ⌊(E.tiles B:ℝ)*fraction E.q⌋₊
def Expert.hash (B s : ℕ) :=
  checks (volume (E.tiles B) E.pairs (E.cutoff B)) (1/2^s)
def Expert.capacity (B s : ℕ) := E.tiles B * E.pairs - (E.hash B s + s)
def Expert.perSite (B s : ℕ) := (E.capacity B s:ℝ) / B

theorem Expert.cap_le (B s : ℕ) : E.capacity B s ≤ B*E.pairs :=
  (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))

theorem Expert.gross_bound {B : ℕ} (hB : 0 < B) (s : ℕ) :
    E.perSite B s ≤ E.gross := by
  have hb := Nat.cast_pos (α := ℝ) |>.mpr hB
  have hl := Nat.cast_pos (α := ℝ) |>.mpr E.hw
  rw [Expert.perSite,Expert.gross,div_le_div_iff₀ hb hl]
  have he : E.capacity B s * E.width ≤ E.pairs * B := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) ?_
    rw [Nat.mul_comm (E.tiles B),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  exact_mod_cast he

def Expert.floorRate (B s : ℕ) :=
  (E.tiles B:ℝ)/B*((E.pairs:ℝ)-perTile E.pairs (fraction E.q)) - (2*s+1:ℝ)/B

theorem Expert.floor_bound (B s : ℕ) : E.floorRate B s ≤ E.perSite B s := by
  have hh : (E.cutoff B:ℝ) ≤ E.tiles B * fraction E.q := Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg _) (fraction_range E.q).1.le)
  have hc := rounded_charge E.pairs (fraction_range E.q).1 (fraction_range E.q).2 hh
    (by positivity : 0 < (1:ℝ)/2^s) (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
  have hlog : log (1/((1:ℝ)/2^s))/log 2 = s := by
    rw [one_div,one_div,inv_inv,Real.log_pow]
    exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [hlog] at hc
  change (E.hash B s:ℝ) ≤ _ at hc
  have hp : E.tiles B*E.pairs ≤ E.capacity B s + (E.hash B s + s) := by
    unfold Expert.capacity
    omega
  have hp' := Nat.cast_le (α := ℝ) |>.mpr hp
  push_cast at hp'
  rw [Expert.perSite,Expert.floorRate,div_mul_eq_mul_div,← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [hc,hp']

theorem Expert.shares (F : Schedule) :
    Tendsto (fun N => (E.tiles (F.B N):ℝ)/F.B N) atTop (𝓝 (1/(E.width:ℝ))) := by
  have hl : (0:ℝ) < E.width := Nat.cast_pos.mpr E.hw
  have h0 := (tendsto_const_nhds (x := 1/(E.width:ℝ)) (f := atTop)).sub
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp F.grow)
  rw [sub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall ?_
    intro N
    have hb : (0:ℝ) < F.B N := Nat.cast_pos.mpr (F.positive N)
    have h : (F.B N:ℝ) < (E.tiles (F.B N):ℝ)*E.width + E.width := by
      exact_mod_cast Nat.lt_div_mul_add (a := F.B N) E.hw
    change 1/(E.width:ℝ) - 1/F.B N ≤ _
    field_simp
    linarith only [h]
  · refine Eventually.of_forall ?_
    intro N
    have hb : (0:ℝ) < F.B N := Nat.cast_pos.mpr (F.positive N)
    have h : (E.tiles (F.B N):ℝ)*E.width ≤ F.B N := by
      exact_mod_cast Nat.div_mul_le_self (F.B N) E.width
    field_simp
    linarith only [h]

theorem Expert.rate_limit (F : Schedule) :
    Tendsto (fun N => E.floorRate (F.B N) (F.s N)) atTop (𝓝 E.net) := by
  have h := ((E.shares F).mul_const ((E.pairs:ℝ)-perTile E.pairs (fraction E.q))).sub
    ((F.hash_zero.const_mul 2).add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp F.grow))
  simp only [mul_zero,zero_add,sub_zero,Function.comp_def] at h
  rw [show 1/(E.width:ℝ)*((E.pairs:ℝ)-perTile E.pairs (fraction E.q)) = E.net by
    unfold Expert.net; ring] at h
  refine h.congr ?_
  intro N
  unfold Expert.floorRate
  ring

end Delivery
end UniversalDistillation
