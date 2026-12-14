module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pathwise regret for the multiplicative update 1 + l x

All entries may depend on past observations. No probabilistic assumptions
are used here. The update uses only field operations and preserves
rationality when the inputs and step size are rational.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace UniversalDistillation
namespace Online
open Real Finset Set

private def correction (u : ℝ) := log (1+u) - u + u^2

private theorem correction_derivative {u : ℝ} (h : 0 < 1+u) :
    HasDerivAt correction (u*(1+2*u)/(1+u)) u := by
  have h₁ := ((hasDerivAt_id' u).const_add 1).log h.ne'
  have h₂ := (h₁.fun_sub (hasDerivAt_id' u)).fun_add ((hasDerivAt_id' u).fun_pow 2)
  convert h₂ using 1
  · rfl
  norm_num
  field_simp
  ring

theorem log_lower {u : ℝ} (hu : -(1/2) ≤ u) :
    u - u^2 ≤ log (1+u) := by
  have hd (x : ℝ) (hx : x ∈ Ici (-(1/2) : ℝ)) :=
    correction_derivative (u := x) (by
      change -(1/2) ≤ x at hx
      linarith)
  have hzero : correction 0 = 0 := by simp [correction]
  have hc : correction 0 ≤ correction u := by
    rcases le_total u 0 with h | h
    · let S := Icc (-(1/2):ℝ) 0
      have hs : S ⊆ Ici (-(1/2):ℝ) := fun _ hx => hx.1
      have ham : AntitoneOn correction S := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x hx => (hd x (hs hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hd x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxs : x ∈ Icc (-(1/2) : ℝ) 0 := interior_subset hx
          rw [(hd x (hs hxs)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hxs.2 (by linarith only [hxs.1]))
            (by linarith only [hxs.1])
      exact ham ⟨hu,h⟩ ⟨by norm_num,le_rfl⟩ h
    · have hs : Ici (0:ℝ) ⊆ Ici (-(1/2):ℝ) := Ici_subset_Ici.mpr (by norm_num)
      have hmo : MonotoneOn correction (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        · exact fun x hx => (hd x (hs hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hd x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have h0 : 0 ≤ x := interior_subset hx
          rw [(hd x (hs h0)).deriv]
          positivity
      exact hmo (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) h h
  rw [hzero] at hc
  unfold correction at hc
  linarith only [hc]

variable {J : Type*}

def wealth (x : ℕ → J → ℝ) (l : ℝ) (t : ℕ) (j : J) : ℝ :=
  ∏ i ∈ range t, (1+l*x i j)

variable [Fintype J]

def totalW (x : ℕ → J → ℝ) (l : ℝ) (t : ℕ) := ∑ j, wealth x l t j
def policy (x : ℕ → J → ℝ) (l : ℝ) (t : ℕ) (j : J) :=
  wealth x l t j / totalW x l t
def gain (x : ℕ → J → ℝ) (l : ℝ) (t : ℕ) := ∑ j, policy x l t j*x t j

variable {x : ℕ → J → ℝ} {l A : ℝ}

omit [Fintype J] in
theorem increment_bound (hl : 0 < l) (ha : l*A ≤ 1/2)
    (hx : ∀ t j, |x t j| ≤ A) (t : ℕ) (j : J) :
    -(1/2) ≤ l*x t j ∧ l*x t j ≤ 1/2 := by
  apply abs_le.mp
  rw [abs_mul,abs_of_pos hl]
  exact (mul_le_mul_of_nonneg_left (hx t j) hl.le).trans ha

omit [Fintype J] in
theorem wealth_pos (hl : 0 < l) (ha : l*A ≤ 1/2)
    (hx : ∀ t j, |x t j| ≤ A) (t : ℕ) (j : J) :
    0 < wealth x l t j := by
  apply prod_pos
  intro i _
  linarith only [(increment_bound hl ha hx i j).1]

variable [Nonempty J]

theorem totalW_pos (hl : 0 < l) (ha : l*A ≤ 1/2)
    (hx : ∀ t j, |x t j| ≤ A) (t : ℕ) :
    0 < totalW x l t :=
  sum_pos (fun j _ => wealth_pos hl ha hx t j) univ_nonempty

theorem policy_sum (hl : 0 < l) (ha : l*A ≤ 1/2)
    (hx : ∀ t j, |x t j| ≤ A) (t : ℕ) :
    ∑ j, policy x l t j = 1 := by
  have hz := totalW_pos hl ha hx t
  simp only [policy,div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ hz.ne'

theorem totalW_step (hl : 0 < l) (ha : l*A ≤ 1/2)
    (hx : ∀ t j, |x t j| ≤ A) (t : ℕ) :
    totalW x l (t+1) = totalW x l t * (1 + l * gain x l t) := by
  have hz := totalW_pos hl ha hx t
  have hh : totalW x l t * gain x l t = ∑ j, wealth x l t j * x t j := by
    unfold gain policy
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    field_simp
  calc
    totalW x l (t+1) = totalW x l t + l * (∑ j, wealth x l t j*x t j) := by
      unfold totalW
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [wealth,prod_range_succ,wealth]
      ring
    _ = _ := by rw [← hh]; ring

theorem potential_upper (hl : 0 < l) (ha : l*A ≤ 1/2)
    (hx : ∀ t j, |x t j| ≤ A) (m : ℕ) :
    log (totalW x l m) ≤ log (Fintype.card J) + l * ∑ t ∈ range m, gain x l t := by
  induction m with
  | zero => simp [totalW,wealth]
  | succ m ih =>
    have hp := totalW_pos hl ha hx m
    have hs := totalW_pos hl ha hx (m+1)
    rw [totalW_step hl ha hx] at hs ⊢
    have he := pos_of_mul_pos_right hs hp.le
    rw [Real.log_mul hp.ne' he.ne',sum_range_succ]
    linarith only [ih,Real.log_le_sub_one_of_pos he]

omit [Fintype J] [Nonempty J] in
theorem comparator_lower (hl : 0 < l) (ha : l*A ≤ 1/2)
    (hx : ∀ t j, |x t j| ≤ A) (m : ℕ) (j : J) :
    l * (∑ t ∈ range m, x t j) - m*l^2*A^2 ≤ log (wealth x l m j) := by
  induction m with
  | zero => simp [wealth]
  | succ m ih =>
    have h := (increment_bound hl ha hx m j).1
    have hp : 0 < 1 + l * x m j := by linarith only [h]
    have hq := pow_le_pow_left₀ (abs_nonneg _) (hx m j) 2
    rw [sq_abs] at hq
    have hs := mul_le_mul_of_nonneg_left hq (sq_nonneg l)
    rw [wealth,prod_range_succ,← wealth,Real.log_mul (wealth_pos hl ha hx m j).ne' hp.ne',
      sum_range_succ,Nat.cast_succ]
    linarith only [ih,log_lower h,hs]

/-- The deterministic regret bound for every realized sequence of score
vectors. The parameter l and all scores can be chosen rationally. -/
theorem pathwise_regret (hl : 0 < l) (ha : l*A ≤ 1/2)
    (hx : ∀ t j, |x t j| ≤ A) (m : ℕ) (j : J) :
    (∑ t ∈ range m, x t j) - log (Fintype.card J) / l - m*l*A^2 ≤
      ∑ t ∈ range m, gain x l t := by
  have hw : wealth x l m j ≤ totalW x l m := by
    unfold totalW
    exact single_le_sum (f := wealth x l m)
      (fun k _ => (wealth_pos hl ha hx m k).le) (mem_univ j)
  have hc := (comparator_lower hl ha hx m j).trans
    ((log_le_log (wealth_pos hl ha hx m j) hw).trans (potential_upper hl ha hx m))
  field_simp
  linarith only [hc]

end Online
end UniversalDistillation
