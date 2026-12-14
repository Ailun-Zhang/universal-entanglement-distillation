module

public import UniversalDistillation.Hashing
public import UniversalDistillation.Proposals

/-!
# One shared symplectic shuffle for an independent table of proposals

The random table assigns one length to each possible true label. Length
zero means abstention. Row choices are independent. All levels and all
false words use one common random hash. Their collision events may be
arbitrarily correlated. The weighting by f permits arbitrary nonnegative
payoffs on the proposal at the true label.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset Pauli Hashing

variable {K : ℕ}
abbrev Length (K : ℕ) := Fin (K+1)
abbrev Table (K : ℕ) := Label K → Length K
abbrev Rows (K : ℕ) := Label K → Length K → ℝ

def otherHit (x y : Label K) (t : Length K) (S : Shuffle K) :=
  if x = y ∨ t.val = 0 then (0:ℝ) else collision (K-t.val) x y S

def conflict (x : Label K) (z : Table K) (S : Shuffle K) : Prop :=
  ∃ y, x ≠ y ∧ (z y).val ≠ 0 ∧ nullSyndrome (K-(z y).val) (S.perm x + S.perm y)

instance (x : Label K) (z : Table K) (S : Shuffle K) : Decidable (conflict x z S) := by
  unfold conflict
  infer_instance

def bad (x : Label K) (z : Table K) (S : Shuffle K) : ℝ :=
  if conflict x z S then 1 else 0

theorem union_cost (x : Label K) (z : Table K) (S : Shuffle K) :
    bad x z S ≤ ∑ y, otherHit x y (z y) S := by
  have hn (y : Label K) : 0 ≤ otherHit x y (z y) S := by
    unfold otherHit collision hit
    split_ifs <;> norm_num
  unfold bad
  split
  next h =>
    obtain ⟨y,hy,ht,hc⟩ := h
    have hs := single_le_sum (f := fun i => otherHit x i (z i) S)
      (fun i _ => hn i) (mem_univ y)
    simpa [otherHit,hy,ht,collision,hit,hc] using hs
  next => exact sum_nonneg (fun i _ => hn i)

def ratio (K : ℕ) : ℝ := Fintype.card (Shuffle K) / (2:ℝ)^K

theorem row_hits (hK : 0 < K) (x y : Label K) (t : Length K) :
    (∑ S, otherHit x y t S) ≤ ratio K * charge t := by
  by_cases h : x = y ∨ t.val = 0
  · simp only [otherHit,ite_eq_left h,sum_const_zero]
    unfold ratio charge
    split <;> positivity
  have hxy := (not_or.mp h).1
  have ht := (not_or.mp h).2
  have hs := Nat.sub_le K t.val
  have h₁ := (collision_exact hK hs hxy).trans_le (escape_bound hK hs)
  have h₂ := (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Shuffle K))).mp h₁
  simp only [otherHit,ite_eq_right h]
  refine h₂.trans_eq ?_
  have hz : (2:ℝ)^(K - t.val)*2^t.val = 2^K := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ t.isLt)]
  rw [ratio,charge,ite_eq_right ht,← hz]
  field_simp

variable {p : Rows K} {f : Length K → ℝ}

theorem single_row (hK : 0 < K) (hp : ∀ i t, 0 ≤ p i t)
    (hn : ∀ i, ∑ t, p i t = 1) (hf : ∀ t, 0 ≤ f t) (x y : Label K) :
    (∑ S, ∑ z, mass p z*f (z x)*otherHit x y (z y) S) ≤
    (∑ t, p x t*f t) * (ratio K * ∑ t, p y t*charge t) := by
  have he : 0 ≤ ∑ t, p x t*f t := sum_nonneg (fun i _ => mul_nonneg (hp _ _) (hf i))
  by_cases h : x = y
  · subst y
    simp only [otherHit,eq_self,true_or,↓reduceIte,mul_zero,sum_const_zero]
    apply mul_nonneg he
    apply mul_nonneg (by unfold ratio; positivity)
    exact sum_nonneg (fun i _ => mul_nonneg (hp _ _) (by unfold charge; split <;> positivity))
  have h₁ (S : Shuffle K) :=
    independent hn h f (fun t => otherHit x y t S)
  simp only [h₁,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ he
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro t _
  rw [← Finset.mul_sum,mul_left_comm (ratio K)]
  exact mul_le_mul_of_nonneg_left (row_hits hK x y t) (hp y t)

/-- Probability mass charged to any false proposal, weighted by a payoff
at the true proposal. No independence across collision events is used. -/
def lost (p : Rows K) (x : Label K) (f : Length K → ℝ) :=
  (∑ S, ∑ z, mass p z*f (z x)*bad x z S) / Fintype.card (Shuffle K)

theorem weighted_conflict (hK : 0 < K) (hp : ∀ i t, 0 ≤ p i t)
    (hn : ∀ i, ∑ t, p i t = 1) (hf : ∀ t, 0 ≤ f t) (x : Label K)
    {ε : ℝ} (budget : (∑ y, ∑ t, p y t*charge t) ≤ 2^K*ε) :
    lost p x f ≤ (∑ t, p x t*f t)*ε := by
  have he : 0 ≤ ∑ t, p x t*f t := sum_nonneg (fun i _ => mul_nonneg (hp _ _) (hf i))
  rw [lost,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ S, ∑ z, ∑ y, mass p z*f (z x)*otherHit x y (z y) S := by
      apply sum_le_sum
      intro S _
      apply sum_le_sum
      intro z _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (union_cost x z S)
        (mul_nonneg (mass_nonneg hp z) (hf _))
    _ = ∑ y, ∑ S, ∑ z, mass p z*f (z x)*otherHit x y (z y) S := by
      rw [show (∑ S, ∑ z, ∑ y, mass p z*f (z x)*otherHit x y (z y) S) =
          ∑ S, ∑ y, ∑ z, mass p z*f (z x)*otherHit x y (z y) S from
        sum_congr rfl (fun _ _ => sum_comm)]
      rw [sum_comm]
    _ ≤ ∑ y, (∑ t, p x t*f t) * (ratio K * ∑ t, p y t*charge t) :=
      sum_le_sum (fun y _ => single_row hK hp hn hf x y)
    _ ≤ _ := by
      rw [← mul_sum,← mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ he
      refine (mul_le_mul_of_nonneg_left budget (show 0 ≤ ratio K by unfold ratio; positivity)).trans_eq ?_
      unfold ratio
      field_simp

theorem conflict_risk (hK : 0 < K) (hp : ∀ i t, 0 ≤ p i t)
    (hn : ∀ i, ∑ t, p i t = 1) (x : Label K)
    {ε : ℝ} (budget : (∑ y, ∑ t, p y t*charge t) ≤ 2^K*ε) :
    (∑ S, ∑ z, mass p z*bad x z S)/Fintype.card (Shuffle K) ≤ ε := by
  simpa [lost,hn] using weighted_conflict hK hp hn (fun _ => zero_le_one) x budget

end Phase
end UniversalDistillation
