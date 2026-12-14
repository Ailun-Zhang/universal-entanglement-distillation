module

public import UniversalDistillation.PrefixCheck

/-!
# Expected loss in a finite learning frame

We pessimistically charge the entire frame if any group has a false
match. The charge is local to a single frame. No event of simultaneous
success over the full experiment is required.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Packet
open Finset Real Filter Online
open scoped Topology

open Pauli Delivery

structure Frame (b k B h q : ℕ) where
  n : ℕ
  μ : Fin n → ℝ
  pos : ∀ w, 0 ≤ μ w
  mass : ∑ w, μ w = 1
  G : ℕ
  group : Fin G → Group (Fin n) k h
  count : ∑ g, (group g).b = b
  seed : ∀ g, (group g).fresh μ
  early : ∀ g w, ¬ (group g).mistake w → (group g).b*k ≤
    (group g).delivered w + ((group g).cost ((group g).word w) + h)
  paid : Fin n → ℕ
  release : ∀ w, (∀ g, ¬ (group g).mistake w) →
    ((∑ g, (group g).delivered w)/B)*(B-2*q) ≤ paid w

variable {b k B h q : ℕ} (W : Frame b k B h q)

def Frame.patternCost (w : Fin W.n) :=
  ∑ g, ((W.group g).cost ((W.group g).word w):ℝ)
def Frame.errors (w : Fin W.n) :=
  ∑ g, if (W.group g).mistake w then (1:ℝ) else 0
def Frame.loss := ∑ w, W.μ w * (b*(k:ℝ) - W.paid w)

private theorem packed_output {Y L : ℕ} (hB : 0 < B)
    (hr : (L/B)*(B-2*q) ≤ Y) (hc : L ≤ b*k) :
    (L:ℝ) ≤ Y+B+(2:ℝ)*q*b*k/B := by
  have h1 : L / B * B ≤ Y + L/B*(2*q) := by
    have hi := Nat.mul_le_mul_left (L/B) (show B ≤ (B-2*q)+2*q by omega)
    rw [Nat.mul_add] at hi
    omega
  have h2 : L ≤ Y + B + L/B*(2*q) := by
    have := Nat.lt_div_mul_add (a := L) hB
    omega
  have h3 : (L/B*(2*q))*B ≤ b*k*(2*q) := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.div_mul_le_self _ _).trans hc)
  have h4 := Nat.cast_le (α := ℝ) |>.mpr h2
  have h5 := Nat.cast_le (α := ℝ) |>.mpr h3
  push_cast at h4 h5
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hB
  field_simp
  linarith only [h5,mul_le_mul_of_nonneg_right h4 hp.le]

theorem Frame.record_bound (hB : 0 < B) (w : Fin W.n) :
    b*(k:ℝ)-W.paid w ≤ W.patternCost w + W.G*h + B +
      2*q*b*k/(B:ℝ) + (b*(k:ℝ))*W.errors w := by
  have hp : 0 ≤ W.patternCost w := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hn (g : Fin W.G) : (0:ℝ) ≤ if (W.group g).mistake w then 1 else 0 := by
    split <;> norm_num
  by_cases hg : ∀ g, ¬ (W.group g).mistake w
  · have h0 : W.errors w = 0 := by simp [Frame.errors,hg]
    have hc := sum_le_sum (s := univ) (fun g _ => (W.group g).cap w)
    rw [← sum_mul,W.count] at hc
    have ha := packed_output hB (W.release w hg) hc
    have he := sum_le_sum (s := univ) (fun g _ => W.early g w (hg g))
    rw [← sum_mul,W.count,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul] at he
    have hf := Nat.cast_le (α := ℝ) |>.mpr he
    push_cast at hf ha
    rw [h0,mul_zero,add_zero,Frame.patternCost]
    linarith only [hf,ha]
  · push Not at hg
    obtain ⟨g,hg⟩ := hg
    have h1 : 1 ≤ W.errors w := by
      have he := single_le_sum (s := univ)
        (f := fun i => if (W.group i).mistake w then (1:ℝ) else 0)
        (fun i _ => hn i) (mem_univ g)
      rw [ite_eq_left hg] at he
      exact he
    exact le_trans (sub_le_self _ (Nat.cast_nonneg _))
      ((le_mul_of_one_le_right (by positivity) h1).trans (le_add_of_nonneg_left (by positivity)))

/-- Only the unconditional single-tile bounds use stationarity. -/
def Frame.marginals (e : ℝ) : Prop :=
  ∀ g i, (∑ w, W.μ w * (W.group g).bad w i) ≤ e

private theorem prefix_mean {e : ℝ} (hm : W.marginals e) :
    (∑ w, W.μ w*W.patternCost w) ≤ b*(1+2*k*e) := by
  have he (g : Fin W.G) :
      (∑ w, W.μ w * ((W.group g).cost ((W.group g).word w):ℝ)) ≤
        (W.group g).b*(1+2*k*e) := by
    have h := sum_le_sum (s := univ) (fun i _ => hm g i)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_comm] at h
    simp only [Group.length_eq,mul_add,sum_add_distrib]
    rw [← sum_mul,W.mass,one_mul]
    have hh : (∑ w, W.μ w*(2*k*∑ i, (W.group g).bad w i)) ≤
        2*k*((W.group g).b*e) := by
      have hid (w : Fin W.n) : W.μ w*(2*k*(∑ i, (W.group g).bad w i)) =
          2*k*(W.μ w*(∑ i, (W.group g).bad w i)) := by ring
      simp only [hid]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa only [Finset.mul_sum] using h) (by positivity)
    linarith only [hh]
  simp only [Frame.patternCost,Finset.mul_sum]
  rw [sum_comm]
  have hh := sum_le_sum (s := univ) (fun g _ => he g)
  rw [← sum_mul,← Nat.cast_sum,W.count] at hh
  exact hh

theorem Frame.expected (hB : 0 < B) {e : ℝ} (hmean : W.marginals e) :
    W.loss ≤ b*(1+2*k*e) + W.G*h + B + 2*q*b*k/(B:ℝ) +
      b*k*((W.G:ℝ)/2^h) := by
  have hf : (∑ w, W.μ w * W.errors w) ≤ (W.G:ℝ)/2^h := by
    simp only [Frame.errors,Finset.mul_sum]
    rw [sum_comm]
    have ht := sum_le_sum (s := univ)
      (fun g _ => (W.group g).mistake_bound W.μ W.pos W.mass (W.seed g))
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_div_assoc,mul_one] at ht
    exact ht
  have hs := sum_le_sum (s := univ) (fun w _ =>
    mul_le_mul_of_nonneg_left (W.record_bound hB w) (W.pos w))
  unfold Frame.loss
  refine hs.trans ?_
  have hid (w : Fin W.n) : W.μ w * (b*k*W.errors w) = b*k*(W.μ w*W.errors w) := by ring
  simp only [mul_add,hid,sum_add_distrib,← Finset.sum_mul,W.mass,one_mul,← Finset.mul_sum]
  exact add_le_add (add_le_add (add_le_add (add_le_add (by simpa only [mul_add] using prefix_mean W hmean) le_rfl)
    le_rfl) le_rfl) (mul_le_mul_of_nonneg_left hf (by positivity))

end Packet
end UniversalDistillation
