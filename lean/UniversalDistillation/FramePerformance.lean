module

public import UniversalDistillation.Expert
public import UniversalDistillation.TileList

/-!
# One fresh expert on one frame

Patterns can be arbitrarily correlated, including across the partition
by past history. The mixture of the cells has the correct one-tile
marginals. The hash seed is uniform after the labels are fixed. The
physical success hypothesis is pointwise on correctable labels with a
unique matching syndrome.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open Budget Pauli Hashing
variable {S : Type*} {M : Task S}

/-- Per-frame counterfactual experiment with history cells indexed by i.
The unnormalized weight p includes the cell probability. The shortfall z
is measured in pairs per input site. -/
structure Frame (E : Expert M) (B s n : ℕ) where
  p : Fin n → Pattern (E.tiles B) E.pairs → ℝ
  z : Fin n → Pattern (E.tiles B) E.pairs → Shuffle (E.tiles B * E.pairs) → ℝ
  nonneg : ∀ i x, 0 ≤ p i x
  total : ∑ i, ∑ x, p i x = 1
  bound : ∀ i x U, z i x U ≤ E.perSite B s
  correct : ∀ i x U, 0 < E.capacity B s → badCount x ≤ E.cutoff B →
    ¬conflict (E.cutoff B) (E.hash B s) x U → z i x U = 0

variable {E : Expert M} {B s n : ℕ} (W : Frame E B s n)

def Frame.marginal (d : Fin (E.tiles B)) :=
  ∑ i, ∑ x, W.p i x * (if x d = 0 then (0:ℝ) else 1)

def Frame.meanGap (i : Fin n) :=
  ∑ x, W.p i x * ((∑ U, W.z i x U) / Fintype.card (Shuffle (E.tiles B*E.pairs)))

private theorem bad_mean {e : ℝ} (h : ∀ d, W.marginal d ≤ e) :
    (∑ i, ∑ x, W.p i x*(badCount x:ℝ)) ≤ E.tiles B*e := by
  have hh := sum_le_sum (s := univ) (fun d _ => h d)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  simp only [badCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Finset.mul_sum,
    Frame.marginal]
  rw [sum_comm (s := (univ : Finset (Fin (E.tiles B))))
    (f := fun d i => ∑ x, W.p i x * (if x d = 0 then (0:ℝ) else 1))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Markov's bound uses the unconditional one-tile means once, after
summing out all histories. -/
theorem Frame.outside {e : ℝ} (hb : 0 < E.tiles B) (h : ∀ d, W.marginal d ≤ e) :
    (∑ i, ∑ x, W.p i x * (if E.cutoff B < badCount x then (1:ℝ) else 0)) ≤
      e/fraction E.q := by
  have hq := (fraction_range E.q).1
  have hb' : (0:ℝ) < E.tiles B := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hq]
  apply (mul_le_mul_iff_right₀ hb').mp
  refine le_trans ?_ (bad_mean W h)
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro x _
  split
  next hx =>
    have hh : (E.tiles B:ℝ)*fraction E.q < badCount x :=
      (Nat.floor_lt (mul_nonneg hb'.le hq.le)).mp hx
    linarith only [mul_le_mul_of_nonneg_left hh.le (W.nonneg i x)]
  next =>
    simp only [mul_zero,zero_mul]
    exact mul_nonneg (W.nonneg i x) (Nat.cast_nonneg _)

private theorem corrected_mean (i : Fin n) (x : Pattern (E.tiles B) E.pairs)
    (hx : badCount x ≤ E.cutoff B) :
    (∑ U, W.z i x U) / Fintype.card (Shuffle (E.tiles B*E.pairs)) ≤
      E.perSite B s * (1/(2:ℝ)^s) := by
  have hn : 0 ≤ E.perSite B s := by unfold Expert.perSite; positivity
  have hp : (0:ℝ) < Fintype.card (Shuffle (E.tiles B*E.pairs)) := by positivity
  by_cases hcap : 0 < E.capacity B s
  · have hkeep : E.hash B s < E.tiles B*E.pairs := by
      unfold Expert.capacity at hcap
      omega
    have hv := zero_lt_one.trans_le (volume_one (E.tiles B) E.pairs (E.cutoff B))
    have he : volume (E.tiles B) E.pairs (E.cutoff B)*escape (E.tiles B*E.pairs) (E.hash B s)
        ≤ 1/(2:ℝ)^s := hash_payment hv (by positivity) hkeep
    have hc := (list_collision (E.cutoff B) x (Nat.zero_le _ |>.trans_lt hkeep) hkeep.le).trans he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hn)
    rw [← mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hp.le
    apply sum_le_sum
    intro U _
    split
    · simpa using W.bound i x U
    next h => rw [W.correct i x U hcap hx h,mul_zero]
  · have hz : E.perSite B s = 0 := by
      simp [Expert.perSite,Nat.eq_zero_of_not_pos hcap]
    rw [hz,zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (sum_nonpos (fun U _ => (W.bound i x U).trans_eq hz)) hp.le

/-- Expected site deficit of this expert, accounting for integer list
charges and the reserved final checks. -/
theorem Frame.deficit_bound {e : ℝ} (hb : 0 < E.tiles B) (hB : 0 < B)
    (he : 0 ≤ e) (h : ∀ d, W.marginal d ≤ e) :
    (∑ i, W.meanGap i) ≤ E.gross*(e/fraction E.q + 1/(2:ℝ)^s) := by
  let η : ℝ := 1/2^s
  have hq := (fraction_range E.q).1
  have hn : 0 ≤ E.perSite B s := by unfold Expert.perSite; positivity
  have hsum : (∑ i, ∑ x, W.p i x * η) = η := by
    simp only [← Finset.sum_mul,W.total,one_mul]
  have hterm (i : Fin n) (x : Pattern (E.tiles B) E.pairs) :
      ((∑ U, W.z i x U) / Fintype.card (Shuffle (E.tiles B*E.pairs))) ≤
        E.perSite B s * ((if E.cutoff B < badCount x then 1 else 0)+η) := by
    split
    next =>
      have hp : (0:ℝ) < Fintype.card (Shuffle (E.tiles B*E.pairs)) := by positivity
      apply le_trans _ (le_mul_of_one_le_right hn (le_add_of_nonneg_right (by unfold η; positivity)))
      rw [div_le_iff₀ hp,mul_comm (E.perSite B s),← nsmul_eq_mul,← card_univ,← sum_const]
      exact sum_le_sum (fun U _ => W.bound i x U)
    next he' =>
      rw [zero_add]
      exact corrected_mean W i x (le_of_not_gt he')
  have hcost := add_le_add (W.outside hb h) hsum.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (E.gross_bound hB s)
    (show 0 ≤ e/fraction E.q + 1/(2:ℝ)^s by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost hn)
  simp only [Frame.meanGap,← sum_add_distrib,← mul_add,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro x _
  rw [mul_left_comm (E.perSite B s)]
  exact mul_le_mul_of_nonneg_left (hterm i x) (W.nonneg i x)

end Delivery
end UniversalDistillation
