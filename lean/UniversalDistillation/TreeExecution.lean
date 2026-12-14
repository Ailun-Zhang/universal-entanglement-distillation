module

public import UniversalDistillation.CausalTree

/-!
# From one-step instruments to the online path law

The controller recurses forward on the tree. The proof traces histories
back from each leaf and identifies their exact marginals, including
unreachable cells. Importance weighting and the conditional moment
identities now follow from the normalized response kernels.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

variable {D : Design} (T : Tree D)

def Tree.back : ℕ → Fin T.n → Fin T.n
  | 0, w => w
  | d+1, w => T.parent (D.m-(d+1)) (Tree.back d w)

def Tree.history (t : ℕ) (w : Fin T.n) := T.back (D.m-t) w

theorem Tree.history_step {t : ℕ} (ht : t < D.m) (w : Fin T.n) :
    T.history t w = T.parent t (T.history (t+1) w) := by
  rw [Tree.history,show D.m-t = D.m-(t+1)+1 by omega,Tree.back,
    show D.m-(D.m-(t+1)+1) = t by omega]
  rfl

theorem Tree.earlier {t s : ℕ} {w v : Fin T.n}
    (h : T.history t w = T.history t v) (hs : s ≤ t) :
    T.history s w = T.history s v := by
  induction t with
  | zero => simpa [show s = 0 by omega] using h
  | succ t ih =>
    by_cases he : s = t+1
    · exact he.symm ▸ h
    apply ih _ (by omega)
    by_cases ht : t < D.m
    · rw [T.history_step ht,T.history_step ht,h]
    · simp [Tree.history,Nat.sub_eq_zero_of_le (show D.m ≤ t+1 by omega),Tree.back] at h
      exact h ▸ rfl

private theorem past_law {d : ℕ} (hd : d ≤ D.m) (f : Fin T.n → ℝ) :
    (∑ w, T.mass D.m w*f (T.back d w)) = ∑ i, T.mass (D.m-d) i*f i := by
  induction d generalizing f with
  | zero => simp [Tree.back]
  | succ d ih =>
    let t := D.m-(d+1)
    have h := ih (by omega) (fun i => f (T.parent t i))
    rw [show D.m-d = t+1 by unfold t; omega] at h
    simp only [Tree.back]
    exact h.trans (T.project t (by unfold t; omega) f)

theorem Tree.history_law {t : ℕ} (ht : t ≤ D.m) (f : Fin T.n → ℝ) :
    (∑ w, T.mass D.m w*f (T.history t w)) = ∑ i, T.mass t i*f i := by
  have h := past_law T (Nat.sub_le D.m t) f
  rw [Nat.sub_sub_self ht] at h
  exact h

theorem Tree.cell_mass {t : ℕ} (ht : t ≤ D.m) (i : Fin T.n) :
    (∑ w, fiber (T.mass D.m) (T.history t) i w) = T.mass t i := by
  have h := T.history_law ht (fun y => if y = i then 1 else 0)
  simpa [fiber,mul_ite] using h

theorem Tree.child_observable {t : ℕ} (ht : t < D.m) (i : Fin T.n) (j : Fin D.J)
    (f : Fin T.n → ℝ) :
    (∑ w, (if T.arm t (T.history (t+1) w) = j then
        fiber (T.mass D.m) (T.history t) i w else 0) * f (T.history (t+1) w)) =
    D.prob (T.pred t i) j * (T.mass t i*T.moment t i j f) := by
  let g := fun v => if T.parent t v = i ∧ T.arm t v = j then f v else 0
  refine Eq.trans ?_ (T.transition t i j f)
  refine Eq.trans ?_ ((T.history_law ht g).trans ?_)
  · apply sum_congr rfl
    intro w _
    unfold fiber g
    rw [T.history_step ht]
    split_ifs <;> simp only [mul_zero,zero_mul] <;> grind
  · apply sum_congr rfl
    intro v _
    unfold g
    split <;> simp

def Tree.pathFeedback (w : Fin T.n) (s : ℕ) (j : Fin D.J) :=
  if s < D.m then feedback D (T.pred s (T.history s w))
    (T.arm s (T.history (s+1) w)) (T.received s (T.history (s+1) w)) j else 0

theorem Tree.capital_path (w : Fin T.n) (t : ℕ) (ht : t ≤ D.m) (j : Fin D.J) :
    T.capital t (T.history t w) j = wealth (T.pathFeedback w) D.step t j := by
  induction t generalizing j with
  | zero => simp [Tree.capital,wealth]
  | succ t ih =>
    rw [Tree.capital,← T.history_step ht,wealth,prod_range_succ,← wealth]
    change T.capital t (T.history t w) j *
      (1+D.step*feedback D (T.pred t (T.history t w))
        (T.arm t (T.history (t+1) w)) (T.received t (T.history (t+1) w)) j) = _
    rw [ih (by omega)]
    simp only [Tree.pathFeedback,show t < D.m from ht,↓reduceIte]

/-- No conditioning on a future winner is introduced. The law on final
leaves realizes the controller and every conditional first moment used
in Run.comparator. -/
def Tree.execute : Run D where
  n := T.n
  μ := T.mass D.m
  hist := T.history
  chosen t w := T.arm t (T.history (t+1) w)
  paid t w := T.received t (T.history (t+1) w)
  pred := T.pred
  gap t i j := T.mass t i * T.moment t i j
    (fun v => D.rate j - (T.received t v / D.B:ℝ))
  nonneg := T.mass_nonnegative D.m
  total := T.mass_one D.m le_rfl
  bounded t ht _ := T.bound t ht _
  past _ _ _ h _ hs :=
    ⟨T.earlier h hs.le,congrArg (T.arm _) (T.earlier h hs)⟩
  weights t _ := T.pred_nonnegative t
  update t ht w := by
    change T.pred t (T.history t w) = policy (T.pathFeedback w) D.step t
    funext j
    simp only [Tree.pred,policy,totalW,T.capital_path w t ht.le]
  mass t ht i j := by
    rw [T.cell_mass ht.le]
    have h := T.child_observable ht i j (fun _ => 1)
    simp only [mul_one] at h
    have hu := T.transition t i j (fun _ => 1)
    simp only [mul_one] at hu
    exact h.trans (hu.symm.trans (T.arm_mass t ht i j))
  deficit t ht i j := T.child_observable ht i j
    (fun v => D.rate j - (T.received t v / D.B:ℝ))

end Delivery
end UniversalDistillation
