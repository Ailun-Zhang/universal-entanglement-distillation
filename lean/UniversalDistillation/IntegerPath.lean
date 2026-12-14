module

public import UniversalDistillation.FiniteOpportunities
public import UniversalDistillation.OnlineSchedule

/-!
# Constructing the finite precision trajectory

Ceiling weights are positive integers when initialized uniformly and
updated from nonnegative feedback. The normalized process has the ratio
invariant used by the regret and opportunity bounds. This construction
is pathwise and hence allows scores obtained from earlier weights.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Rounded
open Finset Real Filter Online
open scoped Topology

open Delivery
variable {J : Type*} [Fintype J] [Nonempty J]

def iterateWeights (x : ℕ → J → ℝ) (l P : ℝ) : ℕ → J → ℝ
  | 0, _ => 1/Fintype.card J
  | t+1, j => update (iterateWeights x l P t) (x t) l P j

variable {l A P : ℝ} (x : ℕ → J → ℝ)

theorem weight_law (hl : 0 < l) (hP : 0 < P) (hx : ∀ t j, 0 ≤ x t j) (t : ℕ) :
    (∀ j, 0 < iterateWeights x l P t j) ∧ (∑ j, iterateWeights x l P t j) = 1 := by
  induction t with
  | zero =>
    constructor
    · intro j
      rw [iterateWeights]
      positivity
    · simp only [iterateWeights,sum_const,card_univ,nsmul_eq_mul]
      field_simp
  | succ t ih =>
    let p := iterateWeights x l P t
    have hu (j : J) : 0 < rounded p (x t) l P j :=
      Nat.cast_pos.mpr (Nat.ceil_pos.mpr (mul_pos hP
        (mul_pos (ih.1 _) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hl.le (hx t _))))))
    have h : 0 < ∑ j, rounded p (x t) l P j := sum_pos (fun j _ => hu j) univ_nonempty
    constructor
    · exact fun j => div_pos (hu j) h
    · change (∑ j, rounded p (x t) l P j / ∑ i, rounded p (x t) l P i) = 1
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      exact mul_inv_cancel₀ h.ne'

def trajectory (hl : 0 < l) (hP : 0 < P) (hx : ∀ t j, 0 ≤ x t j ∧ x t j ≤ A) :
    Path J l A (Fintype.card J/P) where
  p := iterateWeights x l P
  x := x
  positive t := (weight_law x hl hP (fun a b => (hx a b).1) t).1
  total t := (weight_law x hl hP (fun a b => (hx a b).1) t).2
  initial _ := rfl
  bounds := hx
  next t j := by
    obtain ⟨hp,hn⟩ := weight_law x hl hP (fun a b => (hx a b).1) t
    exact rounded_step hn (fun i => (hp i).le) (fun j => (hx t j).1) hl.le hP j

theorem integer_mass (hl : 0 < l) (hP : 0 < P) (hx : ∀ t j, 0 ≤ x t j ∧ x t j ≤ A)
    (ha : l*A ≤ 1) (t : ℕ) :
    (∑ j, rounded (iterateWeights x l P t) (x t) l P j) ≤ 2*P+Fintype.card J := by
  let p := iterateWeights x l P t
  obtain ⟨hp,hn⟩ := weight_law x hl hP (fun a b => (hx a b).1) t
  have hg : gain p (x t) ≤ A := by
    have hh := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hx t j).2 (hp j).le)
    rw [← Finset.sum_mul,hn,one_mul] at hh
    exact hh
  have h := (rounding_budget hn (fun j => (hp j).le) (fun j => (hx t j).1) hl.le hP).2
  rw [mul_add P _ (_ / P),mul_div_cancel₀ _ hP.ne'] at h
  refine h.trans ?_
  exact add_le_add (by
    have hu := (mul_le_mul_of_nonneg_left hg hl.le).trans ha
    linarith only [mul_le_mul_of_nonneg_left hu hP.le]) le_rfl

def roundingRate (m J : ℕ) :=
  ((J:ℝ)*((J:ℝ)/explore m))*scale m*((J:ℝ)/((m:ℝ)*J)^3)

/-- The bound on the surcharge per frame holds even with changing menu
sizes. No logarithmic restriction on the arm count is needed here. -/
theorem rounding_zero (j : ℕ → ℕ) (hj : ∀ m, 0 < j m) :
    Tendsto (fun m => roundingRate m (j m)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · refine Eventually.of_forall ?_
    intro m
    have he := (explore_range m).1
    have hu : 0 < scale m := by linarith only [scale_ge m]
    unfold roundingRate
    positivity
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hm' : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm0 := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hJ := Nat.cast_pos (α := ℝ) |>.mpr (hj m)
  have hs : √(m:ℝ) ≤ m := Real.sqrt_le_iff.mpr ⟨hm0.le,by nlinarith⟩
  have hu : scale m ≤ 2*(m:ℝ) := by
    rw [scale,Nat.cast_max,Nat.cast_ofNat]
    exact max_le (by linarith) ((Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith))
  have hd : denom m ≤ m := Nat.cast_le.mpr
    (max_le hm (Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨hm0.le,by nlinarith⟩)))
  have hp : 0 < denom m := Nat.cast_pos.mpr (le_max_left 1 _)
  have he := mul_le_mul hu hd hp.le (by positivity)
  unfold roundingRate explore
  field_simp
  linarith only [he]

end Rounded
end UniversalDistillation
