module

public import UniversalDistillation.Spill

/-!
# Finite mean charge for the clean-marker decoder

Testing a candidate at its first possible depth gives the raw bound
even when its syndrome collides. A misidentification can invalidate at
most two verification packets. This avoids requiring an error-free
frame, with no independence between group labels.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Packet

variable {b k L d : ℕ} (T : Batches b k L d)

def Batches.bad (v : Fin T.n) :=
  ∑ g, ∑ i, (T.group g).bad v i

def Batches.shortfall (q : ℕ) :=
  ∑ v, T.μ v * (b*(k:ℝ)-T.cleanDelivery q v)

def Batches.marginals (e : ℝ) :=
  ∀ g i, (∑ v, T.μ v * (T.group g).bad v i) ≤ e

theorem Batches.marker_mean {e : ℝ} (h : T.marginals e) :
    (∑ v, T.μ v * T.bad v) ≤ b*e := by
  have hs (g : Fin T.G) : (∑ v, T.μ v * ∑ i, (T.group g).bad v i) ≤
      (T.group g).b*e := by
    have hh := sum_le_sum (s := univ) (fun i _ => h g i)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_comm] at hh
    simp only [Finset.mul_sum]
    exact hh
  have hh := sum_le_sum (s := univ) (fun g _ => hs g)
  rw [← sum_mul,← Nat.cast_sum,T.count,sum_comm] at hh
  unfold Batches.bad
  exact le_trans (le_of_eq (sum_congr rfl (fun v _ => Finset.mul_sum _ _ _))) hh

theorem Batches.raw_cost (v : Fin T.n) :
    b*(k:ℝ) ≤ (T.raw v:ℝ)+b+2*k*T.bad v+T.G*(d+1:ℝ) := by
  have he := sum_le_sum (s := univ) (fun g _ => output_lower (T.group g) v)
  rw [← sum_mul,← Nat.cast_sum,T.count,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,T.count] at he
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at he
  rw [Batches.raw,Batches.bad]
  linarith only [he]

theorem Batches.release_cost (q : ℕ) (hL : 0 < L) (v : Fin T.n) :
    (T.raw v:ℝ) ≤ T.cleanDelivery q v + (2*(L:ℝ))*T.faults v + L + 2*q*b*k/(L:ℝ) := by
  let S := range (T.raw v/L)
  let y := fun j => if T.spoiled v j then 0 else L-2*q
  have h (j : ℕ) : (L:ℝ) ≤ (y j:ℝ) + L*(if T.spoiled v j then (1:ℝ) else 0) + 2*q := by
    by_cases hj : T.spoiled v j
    · simp [y,hj]
    · simp only [y,hj,↓reduceIte,mul_zero,add_zero]
      exact_mod_cast (show L ≤ L-2*q+2*q by omega)
  have hs := sum_le_sum (s := S) (fun j _ => h j)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← Nat.cast_sum,← Finset.mul_sum,
    sum_const,nsmul_eq_mul] at hs
  have hsp := mul_le_mul_of_nonneg_left (T.spill hL v S) (Nat.cast_nonneg (α := ℝ) L)
  have h₁ : (T.raw v:ℝ) < (S.card:ℝ)*L + L := by
    unfold S
    rw [card_range]
    exact_mod_cast Nat.lt_div_mul_add (a := T.raw v) hL
  have h₂ : (S.card:ℝ)*L ≤ b*(k:ℝ) := by
    unfold S
    rw [card_range]
    exact_mod_cast (Nat.div_mul_le_self (T.raw v) L).trans (T.raw_le v)
  have h₃ : S.card*(2*(q:ℝ)) ≤ 2*q*b*k/(L:ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hL)]
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*(q:ℝ) by positivity)]
  have hid : (∑ j ∈ S, y j) = T.cleanDelivery q v := rfl
  rw [hid] at hs
  linarith only [hs,hsp,h₁,h₃]

/-- Exact expected loss in pairs. The d+3 consists of d depth bits,
one clean marker and at most two pairs in expectation for bad matches. -/
theorem Batches.expected (q : ℕ) (hL : 0 < L) (hd : (L:ℝ) ≤ 2^d)
    {e : ℝ} (h : T.marginals e) :
    T.shortfall q ≤ b*(1+2*k*e) + T.G*(d+3:ℝ) + L + 2*q*b*k/(L:ℝ) := by
  let c := (b:ℝ) + T.G*(d+1:ℝ) + L + 2*q*b*k/(L:ℝ)
  have hp (v : Fin T.n) : T.μ v*(b*k-(T.cleanDelivery q v:ℝ)) ≤
      T.μ v*c + (2*k)*(T.μ v*T.bad v) + (2*L)*(T.μ v*T.faults v) := by
    have hh := mul_le_mul_of_nonneg_left (T.raw_cost v) (T.positive v)
    have hu := mul_le_mul_of_nonneg_left (T.release_cost q hL v) (T.positive v)
    unfold c
    linarith only [hh,hu]
  have hu := sum_le_sum (s := univ) (fun v _ => hp v)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,T.total,one_mul,← Finset.mul_sum,
    ← Finset.mul_sum] at hu
  have he := mul_le_mul_of_nonneg_left (T.marker_mean h)
    (show 0 ≤ 2*(k:ℝ) by positivity)
  have hm := mul_le_mul_of_nonneg_left T.mean_faults (show 0 ≤ 2*(L:ℝ) by positivity)
  have hf : 2*(L:ℝ)*(T.G*(1/(2:ℝ)^d)) ≤ 2*T.G := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) T.G)]
  unfold Batches.shortfall
  unfold c at hu
  linarith only [hu,he,hm,hf]

end Controller
end UniversalDistillation
