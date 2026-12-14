module

public import UniversalDistillation.Opportunities

/-!
# A finite delivery bound before the target is reached

In a frame one may thin the fast arm to a prescribed probability.
The lower reward distribution may be different in every frame.
The coupling needs to hold only before the requested delivery level.
An absorbing finite recursion computes the guaranteed probability.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Rounded
open Finset Real Filter Online
open scoped Topology

variable {J : Type*} [Fintype J] [Nonempty J] {l A δ : ℝ}

def floorChance (l δ : ℝ) (m : ℕ) (r : ℝ) :=
  max 0 (1-l*r-m*δ)/2

theorem before_target (R : Path J l A δ) (E : Finset J) (hl : 0 < l) (hδ : 0 ≤ δ)
    (hE : 2*E.card = Fintype.card J) {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {t m : ℕ} (ht : t ≤ m) {r : ℝ} (g : ℕ → ℝ)
    (hreal : ∀ i ∈ range t, (1-γ)*gain (R.p i) (R.x i) ≤ g i)
    (hunder : ∑ i ∈ range t, g i ≤ r) :
    floorChance l δ m r ≤ ∑ j ∈ E, ((1-γ)*R.p t j + γ/Fintype.card J) := by
  unfold floorChance
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),max_le_iff]
  constructor
  · have hn := sub_nonneg.mpr hγ1
    exact mul_nonneg (sum_nonneg (fun j _ => add_nonneg
      (mul_nonneg hn (R.positive t j).le) (div_nonneg hγ (Nat.cast_nonneg _)))) (by norm_num)
  · have hh := opportunity R E hl hδ hE hγ hγ1 t g hreal
    linarith only [hh,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hδ,
      mul_le_mul_of_nonneg_left hunder hl.le]

/-- The index n counts the number of frames left. In a horizon of m
frames use the first-frame law at index m−1. The public good-pilot event
can be included by using subnormalized weights on the retained leaves. -/
structure Offer where
  outcomes : ℕ
  value : Fin outcomes → ℕ
  chance : ℝ
  p : Fin outcomes → ℝ
  nonnegative : ∀ j, 0 ≤ p j
  total : ∑ j, p j = 1
  available : 0 ≤ chance ∧ chance ≤ 1

def step (Q : Offer) (V : ℕ → ℝ) (x : ℕ) :=
  (1-Q.chance)*V x + Q.chance*∑ j, Q.p j * V (x + Q.value j)

def hit (Q : ℕ → Offer) (r : ℕ) : ℕ → ℕ → ℝ
  | 0, x => if r ≤ x then 1 else 0
  | n+1, x => step (Q n) (hit Q r n) x

theorem hit_monotone (Q : ℕ → Offer) (r n : ℕ) : Monotone (hit Q r n) := by
  induction n with
  | zero =>
    intro x y h
    rw [hit,hit]
    split_ifs <;> first | exact le_rfl | norm_num
    omega
  | succ n ih =>
    intro x y h
    rw [hit,hit,step,step]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr (Q n).available.2))
      (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (Q n).available.1)
    exact fun j _ => mul_le_mul_of_nonneg_left (ih (Nat.add_le_add_right h _))
      ((Q n).nonnegative j)

theorem absorbing (Q : ℕ → Offer) (r n : ℕ) (x : ℕ) (h : r ≤ x) : hit Q r n x = 1 := by
  induction n generalizing x with
  | zero => rw [hit,ite_eq_left h]
  | succ n ih =>
    have he (j : Fin (Q n).outcomes) :
        hit Q r n (x+(Q n).value j) = 1 := ih _ (by omega)
    rw [hit,step,ih x h]
    simp only [he,mul_one,(Q n).total]
    ring

/-- At a step with n future frames left, prior(v) is cumulative delivery
before the present decision. The event select and the offered reward
are auxiliary comparison variables on a common refinement of the leaves.
Their conditional law is stated against arbitrary functions of this
prior delivery. This law may be extended freely after hitting the target. -/
structure Coupling (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) (O : Offer)
    (r : ℕ) (prior after : Ω → ℕ) where
  select : Ω → Bool
  offered : Ω → Fin O.outcomes
  paid : ∀ v, prior v ≤ after v
  force : ∀ v, prior v < r → select v = true →
    prior v + O.value (offered v) ≤ after v
  law : ∀ f : ℕ → Fin O.outcomes → ℝ,
    (∑ v, μ v*(if select v then f (prior v) (offered v) else 0)) =
      O.chance * ∑ v, μ v * ∑ j, O.p j*f (prior v) j

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {Q : ℕ → Offer}
  {r n : ℕ} {before after : Ω → ℕ}

theorem coupled_step (hp : ∀ v, 0 ≤ μ v)
    (C : Coupling Ω μ (Q n) r before after) :
    (∑ v, μ v*hit Q r (n+1) (before v)) ≤ ∑ v, μ v*hit Q r n (after v) := by
  let V := hit Q r n
  let f := fun x j => V (x+(Q n).value j) - V x
  have hh (v : Ω) :
      V (before v) + (if C.select v then f (before v) (C.offered v) else 0) ≤
        V (after v) := by
    split
    next hv =>
      unfold f
      rw [add_sub_cancel]
      by_cases ha : before v < r
      · exact hit_monotone Q r n (C.force v ha hv)
      · unfold V
        rw [absorbing Q r n _ (by omega),absorbing Q r n _ (by have := C.paid v; omega)]
    next => rw [add_zero]; exact hit_monotone Q r n (C.paid v)
  have hsum := sum_le_sum (s := univ) (fun v _ =>
    mul_le_mul_of_nonneg_left (hh v) (hp v))
  simp only [mul_add,sum_add_distrib] at hsum
  rw [C.law f] at hsum
  refine le_trans ?_ hsum
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [hit,step]
  simp only [f,mul_sub,sum_sub_distrib,← Finset.sum_mul,(Q n).total,one_mul]
  unfold V
  exact le_of_eq (by ring)

/-- A pathwise guarantee for a fresh fast-arm opportunity gives the
product-law lower bound, including arbitrary inherited history before
each step. Take actual 0 to be the final delivery and actual m to be 0. -/
theorem finite_delivery (hp : ∀ v, 0 ≤ μ v) (Q : ℕ → Offer)
    (r m : ℕ) (actual : ℕ → Ω → ℕ)
    (start : ∀ v, actual m v = 0)
    (law : ∀ n, n < m → Coupling Ω μ (Q n) r (actual (n+1)) (actual n)) :
    (∑ v, μ v)*hit Q r m 0 ≤ ∑ v, if r ≤ actual 0 v then μ v else 0 := by
  let F := fun n => ∑ v, μ v*hit Q r n (actual n v)
  have h (i : ℕ) (hi : i ≤ m) : F i ≤ F 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (coupled_step hp (law i hi)).trans (ih (by omega))
  have h1 := h m le_rfl
  simpa [F,start,hit,mul_ite,← Finset.sum_mul] using h1

end Rounded
end UniversalDistillation
