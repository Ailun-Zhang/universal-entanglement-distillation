module

public import UniversalDistillation.RoundedWeights

/-!
# The probability of a fast arm before reaching the target

Use a fixed half of the menu for fast arms. Every multiplicative
increment is nonnegative. The inverse normalizers are controlled by
the cumulative observable delivery and the integer-rounding toll.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Rounded
open Finset Real Filter Online
open scoped Topology

variable {J : Type*} [Fintype J] {l A δ : ℝ} (R : Path J l A δ)
  (E : Finset J)

def Path.share (t : ℕ) := ∑ j ∈ E, R.p t j

private theorem growth (hl : 0 < l) (t : ℕ) :
    R.share E t ≤ R.share E (t+1)*(1+(l*gain (R.p t) (R.x t)+δ)) := by
  rw [Path.share,Path.share,Finset.sum_mul]
  apply sum_le_sum
  intro j _
  rw [← add_assoc]
  refine le_trans ?_ (R.next t j)
  exact le_mul_of_one_le_right (R.positive t j).le
    (le_add_of_nonneg_right (mul_nonneg hl.le (R.bounds t j).1))

theorem share_floor (hl : 0 < l) (hδ : 0 ≤ δ) (m : ℕ) :
    R.share E 0*(1-∑ i ∈ range m, (l*gain (R.p i) (R.x i)+δ)) ≤ R.share E m := by
  let a := fun t => l*gain (R.p t) (R.x t)+δ
  have hn (t : ℕ) : 0 ≤ a t :=
    add_nonneg (mul_nonneg hl.le (R.gain_nonnegative t)) hδ
  have h0 : 0 ≤ R.share E 0 := sum_nonneg (fun i _ => (R.positive 0 i).le)
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 0 < 1+a m := add_pos_of_pos_of_nonneg one_pos (hn m)
    apply (mul_le_mul_iff_left₀ hp).mp
    refine le_trans ?_ (le_trans ih (growth R E hl m))
    rw [sum_range_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ h0
    change (1-((∑ i ∈ range m, a i)+a m))*(1+a m) ≤ 1-∑ i ∈ range m, a i
    have hs : 0 ≤ ∑ i ∈ range m, a i := sum_nonneg fun i _ => hn i
    linarith only [mul_nonneg hs (hn m),sq_nonneg (a m)]

/-- E is any half-size subset, including the even arm positions. -/
theorem opportunity [Nonempty J] (hl : 0 < l) (hδ : 0 ≤ δ)
    (hE : 2*E.card = Fintype.card J) {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (m : ℕ) (r : ℕ → ℝ) (hreal : ∀ i ∈ range m, (1-γ)*gain (R.p i) (R.x i) ≤ r i) :
    (1-l*(∑ i ∈ range m, r i)-m*δ)/2 ≤
      ∑ j ∈ E, ((1-γ)*R.p m j + γ/Fintype.card J) := by
  have hc : 0 < (Fintype.card J:ℝ) := by positivity
  have hs : 2*(E.card:ℝ) = Fintype.card J := by exact_mod_cast hE
  have h0 : R.share E 0 = 1/2 := by
    simp only [Path.share,R.initial,sum_const,nsmul_eq_mul]
    field_simp
    linarith only [hs]
  have h := share_floor R E hl hδ m
  rw [h0,sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul] at h
  have hr := sum_le_sum hreal
  rw [← Finset.mul_sum] at hr
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  have h2 : E.card*(γ/Fintype.card J) = γ/2 := by
    field_simp
    linarith only [congrArg (fun x => γ*x) hs]
  rw [h2,← Path.share]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hγ1),
    mul_le_mul_of_nonneg_left hr hl.le,
    mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) m)) hδ]

end Rounded
end UniversalDistillation
