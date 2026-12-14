module

public import UniversalDistillation.Azuma

/-!
# Feedback from the delivered length

A finite experiment has one observable arm and one integer delivery per
frame. The two conditional identities below are stated on cells of the past.
They concern the chosen arm alone. Deficits of alternative experiments need
only be specified as unnormalized first moments.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

structure Design where
  m : ℕ
  B : ℕ
  J : ℕ
  γ : ℝ
  u : ℝ
  cap : Fin J → ℕ
  frames : 0 < m
  sites : 0 < B
  arms : 0 < J
  explore : 0 < γ
  limit : γ ≤ 1
  scale : 2 ≤ u
  ceiling : ∀ j, cap j ≤ B*J

def Design.rate (D : Design) (j : Fin D.J) := (D.cap j : ℝ) / D.B
def Design.C (D : Design) := (D.J:ℝ)/D.γ
def Design.A (D : Design) := D.J * D.C
def Design.step (D : Design) := 1/(D.A*D.u)
def Design.regret (D : Design) := D.A*(D.u*log D.J + D.m/D.u)
def Design.radius (D : Design) := D.A*Real.sqrt (2*D.m*log D.m)
def Design.cost (D : Design) := (D.regret + D.radius)/D.m

def Design.prob (D : Design) (p : Fin D.J → ℝ) (j : Fin D.J) :=
  (1-D.γ)*p j + D.γ/D.J

theorem Design.C_ge (D : Design) : 1 ≤ D.C :=
  (one_le_div D.explore).mpr (D.limit.trans (by exact_mod_cast D.arms))

theorem Design.A_pos (D : Design) : 0 < D.A :=
  mul_pos (by exact_mod_cast D.arms) (zero_lt_one.trans_le D.C_ge)

theorem Design.safe (D : Design) : 0 < D.step ∧ D.step*D.A ≤ 1/2 := by
  have ha := D.A_pos
  have hu : 0 < D.u := by linarith only [D.scale]
  refine ⟨one_div_pos.mpr (mul_pos ha hu),?_⟩
  unfold Design.step
  field_simp
  linarith only [D.scale]

theorem Design.rate_bounds (D : Design) (j : Fin D.J) :
    0 ≤ D.rate j ∧ D.rate j ≤ D.J := by
  have hb : 0 < (D.B:ℝ) := by exact_mod_cast D.sites
  refine ⟨by unfold Design.rate; positivity,(div_le_iff₀ hb).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast D.ceiling j

theorem Design.prob_bound (D : Design) {p : Fin D.J → ℝ} (hp : ∀ i, 0 ≤ p i)
    (j : Fin D.J) : 0 < D.prob p j ∧ 1 / D.prob p j ≤ D.C := by
  have hj : (0:ℝ) < D.J := by exact_mod_cast D.arms
  have h := div_pos D.explore hj
  have hh : D.γ/D.J ≤ D.prob p j :=
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr D.limit) (hp j))
  refine ⟨h.trans_le hh,(one_div_le_one_div_of_le h hh).trans_eq ?_⟩
  rw [one_div,inv_div]
  rfl

variable {D : Design}

/-- Sparse importance-weighted feedback. No unchosen arm's reward enters. -/
def inverseWeight (D : Design) (p : Fin D.J → ℝ) (i j : Fin D.J) : ℝ :=
  if i = j then 1 / D.prob p j else 0

def feedback (D : Design) (p : Fin D.J → ℝ) (i : Fin D.J) (Y : ℕ) (j : Fin D.J) :=
  inverseWeight D p i j * (Y/D.B : ℝ)

theorem inverse_bounds {p : Fin D.J → ℝ} (hp : ∀ j, 0 ≤ p j) (i j : Fin D.J) :
    0 ≤ inverseWeight D p i j ∧ inverseWeight D p i j ≤ D.C := by
  have h := D.prob_bound hp j
  unfold inverseWeight
  split
  · exact ⟨(one_div_pos.mpr h.1).le,h.2⟩
  · exact ⟨le_rfl,zero_le_one.trans D.C_ge⟩

/-- The sampling distribution times the observed importance-weighted
vector gives the realized reward exactly. Dropping the exploration term
is valid since every delivery is nonnegative. -/
theorem observable_gain {p : Fin D.J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (i : Fin D.J) (Y : ℕ) :
    (1-D.γ)*(∑ j, p j*feedback D p i Y j) ≤ (Y/D.B:ℝ) := by
  have h : (∑ j, D.prob p j*feedback D p i Y j) = (Y/D.B:ℝ) := by
    rw [sum_eq_single i]
    · simp only [feedback,inverseWeight,↓reduceIte]
      have hh := (D.prob_bound hp i).1
      field_simp
    · exact fun j _ hj => by simp [feedback,inverseWeight,Ne.symm hj]
    · simp
  refine le_trans ?_ h.le
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (div_nonneg D.explore.le (Nat.cast_nonneg _)))
    (mul_nonneg (inverse_bounds hp i j).1 (by positivity))

/-- A history map partitions the leaves of a finite tree. Its range at
each level fits in the leaf index set. Histories may retain finer data
than the public policy sees. -/
structure Run (D : Design) where
  n : ℕ
  μ : Fin n → ℝ
  hist : ℕ → Fin n → Fin n
  chosen : ℕ → Fin n → Fin D.J
  paid : ℕ → Fin n → ℕ
  pred : ℕ → Fin n → Fin D.J → ℝ
  gap : ℕ → Fin n → Fin D.J → ℝ
  nonneg : ∀ w, 0 ≤ μ w
  total : ∑ w, μ w = 1
  bounded : ∀ t, t < D.m → ∀ w, paid t w ≤ D.cap (chosen t w)
  past : ∀ t w v, hist t w = hist t v → ∀ s < t,
    hist s w = hist s v ∧ chosen s w = chosen s v
  weights : ∀ t, t < D.m → ∀ i j, 0 ≤ pred t i j
  update : ∀ t, t < D.m → ∀ w, pred t (hist t w) =
    policy (fun s j => if s < D.m then
      feedback D (pred s (hist s w)) (chosen s w) (paid s w) j else 0) D.step t
  mass : ∀ t, t < D.m → ∀ i j,
    (∑ w, if chosen t w = j then fiber μ (hist t) i w else 0) =
      (∑ w, fiber μ (hist t) i w)*D.prob (pred t i) j
  deficit : ∀ t, t < D.m → ∀ i j,
    (∑ w, (if chosen t w = j then fiber μ (hist t) i w else 0) *
      (D.rate j - (paid t w / D.B:ℝ))) = D.prob (pred t i) j * gap t i j

variable (T : Run D)

def Run.x (w : Fin T.n) (t : ℕ) (j : Fin D.J) :=
  if t < D.m then feedback D (T.pred t (T.hist t w)) (T.chosen t w) (T.paid t w) j else 0

def Run.Y (w : Fin T.n) := ∑ t ∈ range D.m, T.paid t w

def Run.short (N : ℕ) (R : ℝ) :=
  ∑ w, if (T.Y w:ℝ) < N*R then T.μ w else 0

def Run.residual (j : Fin D.J) (t : ℕ) (w : Fin T.n) :=
  if t < D.m then D.rate j *
    (1 - inverseWeight D (T.pred t (T.hist t w)) (T.chosen t w) j)
  else 0

def Run.loss (j : Fin D.J) (t : ℕ) (w : Fin T.n) :=
  inverseWeight D (T.pred t (T.hist t w)) (T.chosen t w) j *
    (D.rate j - (T.paid t w / D.B:ℝ))

theorem Run.nonnegative_loss (j : Fin D.J) (t : ℕ) (ht : t < D.m) (w : Fin T.n) :
    0 ≤ T.loss j t w := by
  by_cases hj : T.chosen t w = j
  · have h := T.bounded t ht w
    rw [hj] at h
    refine mul_nonneg (inverse_bounds (T.weights t ht (T.hist t w)) _ _).1
      (sub_nonneg.mpr ?_)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  · simp [Run.loss,inverseWeight,hj]

theorem Run.x_bound (w : Fin T.n) : ∀ t j, |T.x w t j| ≤ D.A := by
  intro t j
  by_cases ht : t < D.m
  · have hu := (D.rate_bounds (T.chosen t w)).2
    have hv : (T.paid t w / D.B : ℝ) ≤ D.J :=
      le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (T.bounded t ht w))
        (Nat.cast_nonneg _)) hu
    have hc := inverse_bounds (T.weights t ht (T.hist t w)) (T.chosen t w) j
    rw [Run.x,ite_eq_left ht,feedback,abs_of_nonneg (mul_nonneg hc.1 (by positivity))]
    rw [Design.A,mul_comm (D.J:ℝ)]
    exact mul_le_mul hc.2 hv (by positivity) (zero_le_one.trans D.C_ge)
  · simpa [Run.x,ht] using D.A_pos.le

theorem Run.path_bound (w : Fin T.n) (j : Fin D.J) :
    (1-D.γ)*((∑ t ∈ range D.m, T.x w t j)-D.regret) ≤ (T.Y w:ℝ)/D.B := by
  let _ : Nonempty (Fin D.J) := ⟨⟨0,D.arms⟩⟩
  have h := pathwise_regret D.safe.1 D.safe.2 (T.x_bound w) D.m j
  rw [Fintype.card_fin] at h
  have he : (∑ t ∈ range D.m, T.x w t j) - D.regret ≤
      ∑ t ∈ range D.m, gain (T.x w) D.step t := by
    refine le_trans (le_of_eq ?_) h
    have ha := D.A_pos
    have hu : 0 < D.u := by linarith only [D.scale]
    unfold Design.regret Design.step
    field_simp
    ring
  refine le_trans (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr D.limit)) ?_
  rw [Run.Y,Nat.cast_sum,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  apply sum_le_sum
  intro t ht
  have hpred : T.pred t (T.hist t w) = policy (T.x w) D.step t :=
    T.update t (mem_range.mp ht) w
  rw [gain,← hpred,← div_eq_mul_inv]
  unfold Run.x
  simp only [mem_range.mp ht,↓reduceIte]
  exact observable_gain (T.weights t (mem_range.mp ht) _) (T.chosen t w) (T.paid t w)

end Delivery
end UniversalDistillation
