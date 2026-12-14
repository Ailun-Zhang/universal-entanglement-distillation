module

public import UniversalDistillation.DeliveryBound

/-!
# Constructing the controller from a finite causal tree

Each active node has a normalized response kernel for each available
arm. All arms can have different children. Their probabilities are
specified conditional on executing that arm. The tree contains no policy
weights, no exploration probabilities, and no martingale assumption.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

structure Tree (D : Design) where
  n : ℕ
  live : ℕ → Finset (Fin n)
  root : Fin n
  start : root ∈ live 0
  parent : ℕ → Fin n → Fin n
  arm : ℕ → Fin n → Fin D.J
  received : ℕ → Fin n → ℕ
  row : ℕ → Fin n → ℝ
  pos : ∀ t v, 0 ≤ row t v
  dead : ∀ t v, v ∉ live (t+1) → row t v = 0
  normalize : ∀ t, t < D.m → ∀ i ∈ live t, ∀ j,
    (∑ v, if parent t v = i ∧ arm t v = j then row t v else 0) = 1
  bound : ∀ t, t < D.m → ∀ v, received t v ≤ D.cap (arm t v)

variable {D : Design} (T : Tree D)

def Tree.capital : ℕ → Fin T.n → Fin D.J → ℝ
  | 0, _, _ => 1
  | t+1, v, j =>
    let u := Tree.capital t (T.parent t v)
    let p := fun l => u l / ∑ i, u i
    u j*(1+D.step*feedback D p (T.arm t v) (T.received t v) j)

def Tree.pred (t : ℕ) (i : Fin T.n) (j : Fin D.J) :=
  T.capital t i j / ∑ l, T.capital t i l

theorem Tree.capital_pos (t : ℕ) (i : Fin T.n) (j : Fin D.J) : 0 < T.capital t i j := by
  induction t generalizing i j with
  | zero => rw [Tree.capital]; exact one_pos
  | succ t ih =>
    let p := T.pred t (T.parent t i)
    have hp (l : Fin D.J) : 0 ≤ p l := div_nonneg (ih _ _).le
      (sum_nonneg (fun _ _ => (ih _ _).le))
    have he : 0 ≤ feedback D p (T.arm t i) (T.received t i) j :=
      mul_nonneg (inverse_bounds hp _ _).1 (by positivity)
    exact mul_pos (ih _ _) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg D.safe.1.le he))

theorem Tree.pred_nonnegative (t : ℕ) (i : Fin T.n) (j : Fin D.J) : 0 ≤ T.pred t i j :=
  div_nonneg (T.capital_pos _ _ _).le (sum_nonneg (fun _ _ => (T.capital_pos _ _ _).le))

theorem Tree.prob_sum (t : ℕ) (i : Fin T.n) :
    ∑ j, D.prob (T.pred t i) j = 1 := by
  let _ : Nonempty (Fin D.J) := ⟨⟨0,D.arms⟩⟩
  have hu : 0 < ∑ j, T.capital t i j :=
    sum_pos (fun _ _ => T.capital_pos _ _ _) univ_nonempty
  have hp : ∑ j, T.pred t i j = 1 := by
    simp only [Tree.pred,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hu.ne'
  have hj := Nat.cast_pos (α := ℝ) |>.mpr D.arms
  simp only [Design.prob,sum_add_distrib,← Finset.mul_sum,hp,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin]
  field_simp
  ring

def Tree.mass : ℕ → Fin T.n → ℝ
  | 0, i => if i = T.root then 1 else 0
  | t+1, v => Tree.mass t (T.parent t v) *
      D.prob (T.pred t (T.parent t v)) (T.arm t v) * T.row t v

theorem Tree.mass_nonnegative (t : ℕ) (i : Fin T.n) : 0 ≤ T.mass t i := by
  induction t generalizing i with
  | zero => rw [Tree.mass]; split <;> norm_num
  | succ t ih =>
    exact mul_nonneg (mul_nonneg (ih _)
      (D.prob_bound (T.pred_nonnegative t _) _).1.le) (T.pos t i)

private theorem dead_mass (t : ℕ) (i : Fin T.n) (hi : i ∉ T.live t) :
    T.mass t i = 0 := by
  cases t with
  | zero =>
    have h : i ≠ T.root := fun h => hi (h.symm ▸ T.start)
    simp [Tree.mass,h]
  | succ t => simp [Tree.mass,T.dead t i hi]

def Tree.moment (t : ℕ) (i : Fin T.n) (j : Fin D.J) (f : Fin T.n → ℝ) :=
  ∑ v, (if T.parent t v = i ∧ T.arm t v = j then T.row t v else 0)*f v

/-- The contribution of one parent and arm to a child observable. -/
theorem Tree.transition (t : ℕ) (i : Fin T.n) (j : Fin D.J) (f : Fin T.n → ℝ) :
    (∑ v, (if T.parent t v = i ∧ T.arm t v = j then T.mass (t+1) v else 0)*f v) =
    D.prob (T.pred t i) j * (T.mass t i*T.moment t i j f) := by
  rw [Tree.moment,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  split
  next h => rw [Tree.mass,h.1,h.2]; ring
  next => ring

theorem Tree.arm_mass (t : ℕ) (ht : t < D.m) (i : Fin T.n) (j : Fin D.J) :
    (∑ v, if T.parent t v = i ∧ T.arm t v = j then T.mass (t+1) v else 0) =
      T.mass t i*D.prob (T.pred t i) j := by
  have he := T.transition t i j (fun _ => 1)
  by_cases hi : i ∈ T.live t
  · simp only [Tree.moment,mul_one,T.normalize t ht i hi j] at he
    exact he.trans (mul_comm _ _)
  · simpa only [mul_one,dead_mass T t i hi,zero_mul,mul_zero] using he

theorem Tree.parent_mass (t : ℕ) (ht : t < D.m) (i : Fin T.n) :
    (∑ v, if T.parent t v = i then T.mass (t+1) v else 0) = T.mass t i := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => T.arm_mass t ht i j)
  rw [← Finset.mul_sum,T.prob_sum,mul_one,sum_comm] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro v _
  by_cases hv : T.parent t v = i <;> simp [hv]

theorem Tree.project (t : ℕ) (ht : t < D.m) (g : Fin T.n → ℝ) :
    (∑ v, T.mass (t+1) v*g (T.parent t v)) = ∑ i, T.mass t i*g i := by
  simp only [← T.parent_mass t ht,Finset.sum_mul]
  rw [sum_comm (s := univ) (f := fun i v =>
    (if T.parent t v = i then T.mass (t+1) v else 0)*g i)]
  simp [ite_mul]

theorem Tree.mass_one (t : ℕ) (ht : t ≤ D.m) : ∑ i, T.mass t i = 1 := by
  induction t with
  | zero => simp [Tree.mass]
  | succ t ih =>
    have hh := T.project t ht (fun _ => 1)
    simpa only [mul_one] using hh.trans (by simpa using ih (by omega))

end Delivery
end UniversalDistillation
