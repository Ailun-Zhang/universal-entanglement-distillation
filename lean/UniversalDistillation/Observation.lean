module

public import UniversalDistillation.Azuma
public import UniversalDistillation.Feedback

/-!
# From role-resolved first moments to the martingale certificate

An observation contains exactly one chosen arm. The variable z is the
disagreement bit on tests or the latent bad fraction on retained data.
The only conditional inputs are masses and first moments for each arm
and each role. No unobserved arm outcomes are coupled.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace UniversalDistillation
namespace Online
open Finset

structure Observation (J : Type*) where
  arm : J
  test : Bool
  z : ℝ
  low : 0 ≤ z
  high : z ≤ 1

variable {Ω J : Type*} [DecidableEq J]

def cell (μ : Ω → ℝ) (o : Ω → Observation J) (b : Bool) (j : J) (w : Ω) :=
  if (o w).arm = j ∧ (o w).test = b then μ w else 0

def testEstimate (c : ℝ) (a k : J → ℝ) (o : Observation J) (j : J) :=
  if o.arm = j ∧ o.test = true then estimate c (a j) (k j) o.z else 0

def dataReward (a k : J → ℝ) (o : Observation J) :=
  if o.test then 0 else score (a o.arm) (k o.arm) o.z

variable [Fintype J]

def prediction (c γ : ℝ) (p a k : J → ℝ) (o : Observation J) :=
  (1-γ) * ∑ j, p j * testEstimate c a k o j

theorem prediction_eq (c γ : ℝ) (p a k : J → ℝ) (o : Observation J) :
    prediction c γ p a k o =
      if o.test then (1-γ)*p o.arm*estimate c (a o.arm) (k o.arm) o.z else 0 := by
  cases ht : o.test <;> simp [prediction,testEstimate,ht,mul_ite,mul_assoc]

theorem observation_bound {c γ K : ℝ} {p a k : J → ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hk : ∀ j, 1 ≤ k j ∧ k j ≤ K) (o : Observation J) :
    |prediction c γ p a k o - dataReward a k o| ≤ 4*K/c := by
  have hv := arm_bounds hc hc1 (ha o.arm).1 (ha o.arm).2
    (hk o.arm).1 (hk o.arm).2 o.low o.high
  rw [prediction_eq, dataReward]
  cases ht : o.test
  · simpa using hv.2
  · simp only [↓reduceIte,sub_zero,abs_mul]
    have hp' := (hp o.arm).1
    have hγ' := sub_nonneg.mpr hγ1
    rw [abs_of_nonneg hp',abs_of_nonneg hγ']
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hv.1
    exact (mul_le_of_le_one_left hp' (sub_le_self _ hγ)).trans (hp o.arm).2

variable [Fintype Ω]

/-- With c = γ/J, the test count and first moment have a history-independent
factor c. The current mean bad fraction u may depend arbitrarily on history. -/
structure RoleLaw (μ : Ω → ℝ) (o : Ω → Observation J)
    (c γ : ℝ) (p u : J → ℝ) : Prop where
  test_mass : ∀ j, ∑ w, cell μ o true j w = (∑ w, μ w)*c
  test_moment : ∀ j, ∑ w, cell μ o true j w * (o w).z = (∑ w, μ w)*c*(u j/2)
  data_mass : ∀ j, ∑ w, cell μ o false j w = (∑ w, μ w)*((1-γ)*p j)
  data_moment : ∀ j, ∑ w, cell μ o false j w * (o w).z = (∑ w, μ w)*((1-γ)*p j)*u j

variable {c γ : ℝ} {p u : J → ℝ} {o : Ω → Observation J} {μ : Ω → ℝ}

omit [Fintype J] in
theorem arm_balance (hc : 0 < c) (law : RoleLaw μ o c γ p u) (a k : J → ℝ) (j : J) :
    (∑ w, cell μ o true j w * ((1-γ)*p j*estimate c (a j) (k j) (o w).z)) =
      ∑ w, cell μ o false j w * score (a j) (k j) (o w).z := by
  let C := (1-γ)*p j*a j/c
  have ht (w : Ω) : cell μ o true j w * ((1-γ)*p j*estimate c (a j) (k j) (o w).z) =
      cell μ o true j w*(C*(k j-1)) - (cell μ o true j w*(o w).z)*(C*4*k j) := by
    unfold C estimate
    ring
  have hd (w : Ω) : cell μ o false j w * score (a j) (k j) (o w).z =
      cell μ o false j w*(a j*(k j-1)) - (cell μ o false j w*(o w).z)*(a j*2*k j) := by
    unfold score
    ring
  simp only [ht,hd,sum_sub_distrib,← Finset.sum_mul,law.test_mass,law.data_mass,
    law.test_moment,law.data_moment]
  unfold C
  field_simp
  ring

theorem zero_drift (hc : 0 < c) (law : RoleLaw μ o c γ p u) (a k : J → ℝ) :
    ∑ w, μ w * (prediction c γ p a k (o w) - dataReward a k (o w)) = 0 := by
  have h (w : Ω) : μ w * (prediction c γ p a k (o w) - dataReward a k (o w)) =
      ∑ j, (cell μ o true j w * ((1-γ)*p j*estimate c (a j) (k j) (o w).z) -
        cell μ o false j w * score (a j) (k j) (o w).z) := by
    rw [prediction_eq]
    cases ht : (o w).test <;>
      simp [cell,dataReward,ht,ite_mul]
  simp only [h]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro j _
  rw [Finset.sum_sub_distrib,arm_balance hc law,sub_self]

variable {H : Type*} [DecidableEq H]

/-- Verification of the finite-history certificate used by online_error.
The history need only determine the policy and the previous score gap.
It can include the past virtual labels. -/
theorem history_of_roles {a k : J → ℝ} {K : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hk : ∀ j, 1 ≤ k j ∧ k j ≤ K)
    (hμ : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1)
    (obs : ℕ → Ω → Observation J) (h : ℕ → Ω → H)
    (P U : ℕ → H → J → ℝ) (y : ℕ → H → ℝ)
    (hp : ∀ t i j, 0 ≤ P t i j ∧ P t i j ≤ 1)
    (roles : ∀ t i, RoleLaw (fiber μ (h t) i) (obs t) c γ (P t i) (U t i))
    (previous : ∀ t w, cumulative (fun s v =>
        prediction c γ (P s (h s v)) a k (obs s v) - dataReward a k (obs s v)) t w =
      y t (h t w)) :
    History μ (fun t w => prediction c γ (P t (h t w)) a k (obs t w)
      - dataReward a k (obs t w)) h y (4*K/c) := by
  refine ⟨hμ,hm,?_,previous,?_⟩
  · exact fun t w => observation_bound hc hc1 hγ hγ1 (hp t (h t w)) ha hk (obs t w)
  · intro t i
    refine Eq.trans ?_ (zero_drift hc (roles t i) a k)
    apply sum_congr rfl
    intro w _
    by_cases hw : h t w = i
    · rw [hw]
    · simp [fiber,hw]

end Online
end UniversalDistillation
