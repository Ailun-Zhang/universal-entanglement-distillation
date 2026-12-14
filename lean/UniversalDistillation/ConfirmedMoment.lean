module

public import UniversalDistillation.ConfirmedRate
public import UniversalDistillation.FramePrice

/-!
# A joint exponential budget for irrevocably confirmed outputs

The marked-history comparison is now used on the positive effect for
passing the previous and the current releases. It is imposed on records
visible by that time. The conditional success cost then retains the
entire Schmidt dimension factor. Different cells may carry different
mark probabilities, output sizes and incoming memory widths.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Confirmed
open Finset Real Filter Online
open scoped Topology

open Memory Delivery

variable {P : Process}

/-- A lower bound on the marked portion of the through-current success
mass. The quantity loss is the marked part of the current first failure. -/
structure Moment (P : Process) where
  price : ℕ → Fin P.cells → ℝ
  passed : ℕ → Fin P.cells → ℝ
  loss : ℕ → Fin P.cells → ℝ
  positive : ∀ t, t < P.steps → ∀ i, 0 ≤ price t i
  compare : ∀ t, t < P.steps → ∀ i, price t i*P.slice t i (t+1) ≤ passed t i
  error : ∀ t, t < P.steps → ∀ i, 0 ≤ loss t i ∧ loss t i ≤ P.hazard t i
  rank : ∀ t, t < P.steps → ∀ i,
    Schmidt (P.incoming t i) (P.issued t i) (passed t i) (loss t i)

def Process.extra (P : Process) (t : ℕ) (i : Fin P.cells) :=
  P.issued t i - P.incoming t i

def Process.charge (P : Process) (t : ℕ) (i : Fin P.cells) := (2:ℝ)^(P.extra t i)-1

theorem Process.charge_nonneg (P : Process) (t : ℕ) (i : Fin P.cells) :
    0 ≤ P.charge t i := sub_nonneg.mpr (one_le_pow₀ (by norm_num))

def Process.sumCharge (P : Process) (h : Fin P.leaves) :=
  ∑ t ∈ range P.steps, P.charge t (P.record t h)

def Process.pass (P : Process) (h : Fin P.leaves) := P.alive P.steps h

private theorem split_cells (P : Process) (t : ℕ) (f : Fin P.cells → ℝ) :
    (∑ h, P.pass h * f (P.record t h)) = ∑ i, f i * P.slice t i P.steps := by
  simp only [Process.slice,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin P.cells)))]
  apply sum_congr rfl
  intro h _
  simp [mul_ite,Process.pass,mul_comm]

variable (C : Moment P)

theorem Moment.cell_bound (t : ℕ) (ht : t < P.steps) (i : Fin P.cells) :
    C.price t i * P.charge t i * P.slice t i P.steps ≤ P.hazard t i := by
  have h := (mul_le_mul_of_nonneg_left (P.slice_mono t i (show t+1 ≤ P.steps from ht))
    (C.positive t ht i)).trans (C.compare t ht i)
  have hs : P.charge t i*C.passed t i ≤ C.loss t i :=
    schmidt_cost (C.rank t ht i) (C.error t ht i).1
  linarith only [mul_le_mul_of_nonneg_left h (P.charge_nonneg t i),hs,(C.error t ht i).2]

/-- One budget for every local exponential excess on the final all-pass
submeasure. The sum is over the actual chronology. -/
theorem Moment.joint :
    (∑ h, P.pass h*∑ t ∈ range P.steps,
      C.price t (P.record t h)*P.charge t (P.record t h)) ≤ P.risk := by
  simp only [Finset.mul_sum]
  rw [sum_comm,← P.first_failure]
  apply sum_le_sum
  intro t ht
  rw [split_cells P t (fun i => C.price t i*P.charge t i)]
  exact sum_le_sum (fun i _ => C.cell_bound t (mem_range.mp ht) i)

include C in
theorem moment_fixed {ζ : ℝ} (hζ : 0 < ζ)
    (hl : ∀ t, t < P.steps → ∀ i, ζ ≤ C.price t i) :
    (∑ h, P.pass h*P.sumCharge h) ≤ P.risk/ζ := by
  rw [le_div_iff₀' hζ]
  refine le_trans ?_ C.joint
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro h _
  rw [mul_left_comm,Process.sumCharge,Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg _ _)
  exact sum_le_sum (fun t ht =>
    mul_le_mul_of_nonneg_right (hl t (mem_range.mp ht) _) (P.charge_nonneg _ _))

theorem Process.pass_mass (P : Process) :
    (∑ h, P.pass h) = 1-P.risk := by
  rw [Process.risk,sum_sub_distrib,P.total,sub_sub_cancel]
  rfl

theorem Process.pass_tail (P : Process) (t : ℝ) :
    P.excessMass t-P.risk ≤
      ∑ h, if t+P.carried h ≤ P.output h then P.pass h else 0 := by
  rw [Process.excessMass,Process.risk,← sum_sub_distrib]
  apply sum_le_sum
  intro h _
  split
  · rw [sub_sub_cancel]
    exact le_rfl
  next =>
    rw [zero_sub]
    exact neg_nonpos.mpr (sub_nonneg.mpr (P.decreasing 0 _ (Nat.zero_le _) h))

private theorem tangent (u v : ℝ) : exp u * (1+(v-u)) ≤ exp v := by
  rw [add_comm,← le_div_iff₀' (exp_pos u),← exp_sub]
  exact Real.add_one_le_exp _

/-- Jensen on a realized path. A single large issue is charged for
every excess qubit, with no separate large-frame truncation. -/
theorem path_jensen (P : Process) (h : Fin P.leaves) (u : ℝ) :
    P.steps*(exp u-1) + exp u*((P.output h-P.carried h)*log 2-P.steps*u) ≤
      P.sumCharge h := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hv (t : ℕ) (i : Fin P.cells) :
      exp u-1 + exp u*(((P.issued t i:ℝ)-P.incoming t i)*log 2-u) ≤ P.charge t i := by
    have ht := tangent u (P.extra t i * log 2)
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at ht
    have he : (P.issued t i:ℝ)-P.incoming t i ≤ P.extra t i := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show P.issued t i ≤ P.extra t i + P.incoming t i by
        unfold Process.extra
        omega)
    have hc := mul_le_mul_of_nonneg_right he hl.le
    unfold Process.charge
    linarith only [ht,mul_le_mul_of_nonneg_left hc (exp_pos u).le]
  have hh := sum_le_sum (s := range P.steps) (fun t _ => hv t (P.record t h))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← Finset.mul_sum,
    sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← Finset.sum_mul,sum_sub_distrib] at hh
  exact hh

private theorem path_charge (P : Process) (h : Fin P.leaves) {t : ℝ}
    (hm : 0 < P.steps) (he : t+P.carried h ≤ P.output h) :
    P.steps * (exp (t * log 2 / P.steps) - 1) ≤ P.sumCharge h := by
  let u := t * log 2 / P.steps
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hu : (P.steps:ℝ)*u = t*log 2 := by unfold u; field_simp
  have hδ : 0 ≤ (P.output h-P.carried h)*log 2-P.steps*u := by
    have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
    rw [hu]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by linarith) hl.le)
  exact (le_add_of_nonneg_right (mul_nonneg (exp_pos u).le hδ)).trans (path_jensen P h u)

include C in
/-- One-sided tail with the full dimension factor. Large issues do not
need to be carved out as a separate event. -/
theorem exponential_excess (hm : 0 < P.steps) {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 ≤ t)
    (hl : ∀ i, i < P.steps → ∀ j, ζ ≤ C.price i j) :
    P.steps*(exp (t * log 2 / P.steps) - 1)*(P.excessMass t-P.risk) ≤ P.risk/ζ := by
  have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h0 : 0 ≤ (P.steps:ℝ)*(exp (t*log 2/P.steps)-1) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
  refine le_trans (mul_le_mul_of_nonneg_left (P.pass_tail t) h0) ?_
  refine le_trans ?_ (moment_fixed C hζ hl)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro h _
  have hp : 0 ≤ P.pass h := P.nonneg _ _
  split
  next hx =>
    rw [mul_comm _ (P.pass h)]
    exact mul_le_mul_of_nonneg_left (path_charge P h hm hx) hp
  next =>
    rw [mul_zero]
    exact mul_nonneg hp (sum_nonneg (fun i _ => P.charge_nonneg i _))

include C in
/-- Jensen on the joint success submeasure. Incoming widths may be
record dependent. The missing mass is assigned zero excess. -/
theorem mean_excess (hm : 0 < P.steps) {ζ : ℝ} (hζ : 0 < ζ)
    (hl : ∀ i, i < P.steps → ∀ j, ζ ≤ C.price i j) :
    (∑ h, P.pass h*(P.output h-P.carried h)) ≤
      P.steps*log (1+P.risk/ζ/P.steps)/log 2 := by
  let m := (P.steps:ℝ)
  let u := log (1+P.risk/ζ/m)
  have hm' : 0 < m := Nat.cast_pos.mpr hm
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he : m*(exp u-1) = P.risk/ζ := by
    unfold u
    rw [Real.exp_log (add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (div_nonneg P.risk_nonnegative hζ.le) hm'.le)),add_sub_cancel_left]
    field_simp
  let total := ∑ h, P.pass h * (P.output h-P.carried h)
  let offset := m*(exp u-1)-exp u*(m*u)
  have hoff : offset ≤ 0 := by
    have hh := tangent u 0
    rw [Real.exp_zero] at hh
    unfold offset
    linarith only [mul_le_mul_of_nonneg_left hh hm'.le]
  have hs (h : Fin P.leaves) :
      P.pass h * offset + (exp u*log 2)*(P.pass h*(P.output h-P.carried h)) ≤
      P.pass h*P.sumCharge h := by
    have ht := mul_le_mul_of_nonneg_left (path_jensen P h u) (P.nonneg P.steps h)
    change P.pass h * (m*(exp u-1)+exp u*((P.output h-P.carried h)*log 2-m*u)) ≤
      P.pass h*P.sumCharge h at ht
    unfold offset
    linarith only [ht]
  have hh := (sum_le_sum (s := univ) (fun h _ => hs h)).trans (moment_fixed C hζ hl)
  rw [sum_add_distrib,← sum_mul,← Finset.mul_sum,P.pass_mass,← he] at hh
  change (1-P.risk)*offset + exp u*log 2*total ≤ _ at hh
  have h₁ := mul_nonpos_of_nonneg_of_nonpos P.risk_nonnegative hoff
  change total ≤ m*u/log 2
  rw [le_div_iff₀ hlog]
  apply (mul_le_mul_iff_right₀ (exp_pos u)).mp
  unfold offset at *
  linarith only [h₁,hh]

end Confirmed
end UniversalDistillation
