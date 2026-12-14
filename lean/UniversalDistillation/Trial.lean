module

public import UniversalDistillation.OnlineFinite
public import UniversalDistillation.Observation

/-!
# A finite online experiment

The history map partitions the finite path space at each time. Its cells
may include previous virtual labels. The policy is fixed by the observable
test record. Each pair of test and data roles has its own conditional bad
fraction. All probabilistic assumptions concern the actual finite horizon.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Rate
open Finset Real Filter Online
open scoped Topology

structure Plan where
  m : ℕ
  L : ℕ
  J : ℕ
  γ : ℝ
  u : ℝ
  ξ : ℝ
  a : Fin J → ℝ
  k : Fin J → ℝ
  hm : 0 < m
  hL : 0 < L
  hJ : 0 < J
  hγ : 0 < γ
  hγ1 : γ ≤ 1
  hu : 2 ≤ u
  hξ : 0 < ξ
  hξ1 : ξ ≤ 1
  ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1
  hk : ∀ j, 1 ≤ k j ∧ k j ≤ J

def Plan.c (P : Plan) := P.γ / P.J
def Plan.A (P : Plan) := 4*(P.J:ℝ) / P.c
def Plan.step (P : Plan) := 1/(P.A*P.u)
def Plan.radius (P : Plan) := Real.sqrt (2*P.m*log (1/P.ξ))
def Plan.regret (P : Plan) := P.A*(P.u*log P.J + P.m/P.u)
def Plan.cost (P : Plan) := P.regret + 2*P.A*P.radius

private theorem Jpos (P : Plan) : 0 < (P.J:ℝ) := by exact_mod_cast P.hJ
private theorem upos (P : Plan) : 0 < P.u := by linarith only [P.hu]

theorem Plan.c_range (P : Plan) : 0 < P.c ∧ P.c ≤ 1 := by
  have hj : 1 ≤ (P.J:ℝ) := by exact_mod_cast P.hJ
  exact ⟨div_pos P.hγ (Jpos P),(div_le_one (Jpos P)).mpr (P.hγ1.trans hj)⟩

theorem Plan.positive (P : Plan) : 0 < P.A ∧ 0 < P.step ∧ P.step*P.A ≤ 1/2 := by
  have ha : 0 < P.A := div_pos (mul_pos (by norm_num) (Jpos P)) P.c_range.1
  have hu := upos P
  refine ⟨ha,one_div_pos.mpr (mul_pos ha hu),?_⟩
  unfold Plan.step
  field_simp
  linarith only [P.hu]

def Plan.est (P : Plan) (o : ℕ → Observation (Fin P.J)) (t : ℕ) (j : Fin P.J) :=
  if t < P.m then testEstimate P.c P.a P.k (o t) j else 0

/-- The payoffs given to the multiplicative update really are bounded
by the advertised importance-weight factor. -/
theorem Plan.est_bound (P : Plan) (o : ℕ → Observation (Fin P.J)) :
    ∀ t j, |P.est o t j| ≤ P.A := by
  intro t j
  unfold Plan.est testEstimate
  split_ifs
  · exact (arm_bounds P.c_range.1 P.c_range.2 (P.ha j).1 (P.ha j).2
      (P.hk j).1 (P.hk j).2 (o t).low (o t).high).1
  all_goals simpa using P.positive.1.le

theorem Plan.comparison (P : Plan) (o : ℕ → Observation (Fin P.J)) (j : Fin P.J) :
    (∑ t ∈ range P.m, P.est o t j) - P.regret ≤
      ∑ t ∈ range P.m, gain (P.est o) P.step t := by
  let _ : Nonempty (Fin P.J) := ⟨⟨0,P.hJ⟩⟩
  have h := pathwise_regret P.positive.2.1 P.positive.2.2 (P.est_bound o) P.m j
  rw [Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  have ha := P.positive.1
  have hu := upos P
  unfold Plan.regret Plan.step
  field_simp
  ring

/-- Histories are numbered by representatives in a finite leaf set.
Nonempty cells of a partition can always be labelled this way. -/
structure Trial (P : Plan) where
  n : ℕ
  μ : Fin n → ℝ
  obs : ℕ → Fin n → Observation (Fin P.J)
  hist : ℕ → Fin n → Fin n
  pred : ℕ → Fin n → Fin P.J → ℝ
  current : ℕ → Fin n → Fin P.J → ℝ
  nonneg : ∀ w, 0 ≤ μ w
  total : ∑ w, μ w = 1
  past : ∀ t w v, hist t w = hist t v → ∀ s < t,
    hist s w = hist s v ∧ obs s w = obs s v
  update : ∀ t, t < P.m → ∀ w,
    pred t (hist t w) = policy (P.est (fun s => obs s w)) P.step t
  roles : ∀ t, t < P.m → ∀ i,
    RoleLaw (fiber μ (hist t) i) (obs t) P.c P.γ (pred t i) (current t i)

variable {P : Plan} (T : Trial P)

def Trial.prediction (t : ℕ) (w : Fin T.n) :=
  if t < P.m then Online.prediction P.c P.γ (T.pred t (T.hist t w)) P.a P.k (T.obs t w)
  else 0

def Trial.actual (t : ℕ) (w : Fin T.n) :=
  if t < P.m then dataReward P.a P.k (T.obs t w) else 0

def Trial.proposed (w : Fin T.n) :=
  certificate T.prediction P.L P.A P.ξ P.m w

def Trial.count (j : Fin P.J) (t : ℕ) (w : Fin T.n) :=
  if t < P.m ∧ (T.obs t w).arm = j ∧ (T.obs t w).test = true then (1:ℝ) else 0

def Trial.wrong (j : Fin P.J) (t : ℕ) (w : Fin T.n) :=
  T.count j t w * (T.obs t w).z

private theorem probabilities (t : ℕ) (ht : t < P.m) (w : Fin T.n) (j : Fin P.J) :
    0 ≤ T.pred t (T.hist t w) j ∧ T.pred t (T.hist t w) j ≤ 1 := by
  let _ : Nonempty (Fin P.J) := ⟨⟨0,P.hJ⟩⟩
  let o := fun s => T.obs s w
  have hp (i : Fin P.J) : 0 ≤ policy (P.est o) P.step t i := div_nonneg
    (wealth_pos P.positive.2.1 P.positive.2.2 (P.est_bound o) t i).le
    (totalW_pos P.positive.2.1 P.positive.2.2 (P.est_bound o) t).le
  rw [T.update t ht w]
  exact ⟨hp j, (single_le_sum (f := policy (P.est o) P.step t)
    (fun i _ => hp i) (mem_univ j)).trans_eq
    (policy_sum P.positive.2.1 P.positive.2.2 (P.est_bound o) t)⟩

/-- A cumulative sum that is constant within every history cell admits
a history-indexed representation. This also handles empty cells. -/
private theorem history (d : ℕ → Fin T.n → ℝ) {A : ℝ}
    (hb : ∀ t w, |d t w| ≤ A)
    (hc : ∀ t w v, T.hist t w = T.hist t v → ∀ s < t, d s w = d s v)
    (hz : ∀ t i, ∑ w, fiber T.μ (T.hist t) i w*d t w = 0) :
    ∃ y, History T.μ d T.hist y A := by
  classical
  let y := fun (t : ℕ) (i : Fin T.n) =>
    if h : ∃ w, T.hist t w = i then cumulative d t h.choose else 0
  refine ⟨y,T.nonneg,T.total,hb,?_,hz⟩
  intro t w
  have h : ∃ v, T.hist t v = T.hist t w := ⟨w,rfl⟩
  unfold y
  rw [dite_eq_left h]
  exact sum_congr rfl (fun s hs => hc t w _ h.choose_spec.symm s (mem_range.mp hs))

theorem Trial.data_history :
    ∃ y, History T.μ (fun t w => T.prediction t w - T.actual t w) T.hist y P.A := by
  apply history
  · intro t w
    unfold Trial.prediction Trial.actual
    by_cases ht : t < P.m
    · simp only [ht,↓reduceIte]
      exact observation_bound P.c_range.1 P.c_range.2 P.hγ.le P.hγ1
        (probabilities T t ht w) P.ha P.hk (T.obs t w)
    · simpa [ht] using P.positive.1.le
  · intro t w v h s hs
    obtain ⟨hh,ho⟩ := T.past t w v h s hs
    simp only [Trial.prediction,Trial.actual,hh,ho]
  · intro t i
    by_cases ht : t < P.m
    · refine Eq.trans ?_ (zero_drift P.c_range.1 (T.roles t ht i) P.a P.k)
      apply sum_congr rfl
      intro w _
      by_cases hw : T.hist t w = i
      · simp [Trial.prediction,Trial.actual,ht,hw]
      · simp [fiber,hw]
    · simp [Trial.prediction,Trial.actual,ht]

theorem Trial.count_history (j : Fin P.J) :
    ∃ y, History T.μ (fun t w => if t < P.m then P.c - T.count j t w else 0) T.hist y 1 := by
  apply history
  · intro t w
    obtain ⟨hc,hc'⟩ := P.c_range
    unfold Trial.count
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · intro t w v h s hs
    simp only [Trial.count,(T.past t w v h s hs).2]
  · intro t i
    by_cases ht : t < P.m
    · have h := (T.roles t ht i).test_mass j
      simp only [ht,↓reduceIte,mul_sub,sum_sub_distrib,← Finset.sum_mul,sub_eq_zero]
      simpa [cell,Trial.count,ht,mul_ite] using h.symm
    · simp [ht]

end Rate
end UniversalDistillation
