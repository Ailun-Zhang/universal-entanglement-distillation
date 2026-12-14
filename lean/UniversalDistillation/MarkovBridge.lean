module

public import UniversalDistillation.MemoryLower

/-!
# Two-state bridges and sparse-mark likelihood comparisons

False denotes a good hidden site, true a bad site. Conditional on the
two exterior endpoints, all internal paths have total unnormalized
mass at most one. An all-bad path produces a uniform phase word.
The observable record is represented by any nonnegative likelihood on
the full phase alphabet, including outcomes of incompatible protocols.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Memory
open Finset Real Filter Online
open scoped Topology

open Phase

def transition (a b : ℝ) (start finish : Bool) : ℝ :=
  if start then (if finish then 1-b else b) else (if finish then a else 1-a)

def bridgeMass (a b : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, x, y => transition a b x y
  | l+1, x, y => transition a b x false*bridgeMass a b l false y +
                 transition a b x true*bridgeMass a b l true y

def allBad (a b : ℝ) (l : ℕ) (x y : Bool) :=
  transition a b x true * (1-b)^(l-1) * transition a b true y

def markRate (a b : ℝ) (l : ℕ) := (a*b/(1-b))*((1-b)/2)^l

structure Chain (a b : ℝ) : Prop where
  enter : 0 < a
  exitB : 0 < b
  short : b ≤ 1/2
  rare : a ≤ 1-b

variable {a b : ℝ}

theorem bridge_mass_bound (H : Chain a b) (l : ℕ) (x y : Bool) :
    bridgeMass a b l x y ≤ 1 := by
  obtain ⟨ha,hb,hu,hv⟩ := H
  induction l generalizing x with
  | zero => cases x <;> cases y <;> simp [bridgeMass,transition] <;> linarith
  | succ l ih =>
    have h0 : 0 ≤ transition a b x false := by cases x <;> simp [transition] <;> linarith
    have h1 : 0 ≤ transition a b x true := by cases x <;> simp [transition] <;> linarith
    have hs : transition a b x false + transition a b x true = 1 := by
      cases x <;> simp [transition]
    rw [bridgeMass]
    linarith only [mul_le_mul_of_nonneg_left (ih false) h0,
      mul_le_mul_of_nonneg_left (ih true) h1,hs]

theorem mark_positive (H : Chain a b) (l : ℕ) : 0 < markRate a b l := by
  have hp : 0 < 1-b := by linarith only [H.short]
  have ha := H.enter
  have hb := H.exitB
  unfold markRate
  positivity

theorem mark_bound (H : Chain a b) {l B : ℕ} (hl : 0 < l) (hB : l ≤ B)
    (x y : Bool) : markRate a b B * 2^l ≤ allBad a b l x y := by
  have hp : 0 < 1-b := by linarith only [H.short]
  have ha := H.enter
  have hb := H.exitB
  have hin : a ≤ transition a b x true := by
    cases x <;> simp [transition,H.rare]
  have hout : b ≤ transition a b true y := by
    cases y <;> simp [transition]; linarith only [H.short]
  have hθ : (1-b)/2 ≤ 1 := by linarith
  have he : markRate a b B ≤ markRate a b l :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hθ hB) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right he (by positivity)) ?_
  have hid : markRate a b l * 2^l = a * (1-b)^(l-1) * b := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [markRate,div_pow,pow_succ (1-b),Nat.succ_sub_one]
    field_simp
  rw [hid,allBad]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hin (by positivity)) hout hb.le
    (mul_nonneg (ha.le.trans hin) (by positivity))

/-- One positive history weight, further split according to a particular
segment mark. Exterior paths may be pooled whenever they have the same
other marks. Their mixture of internal phase words can be arbitrary. -/
structure Bridge (B : ℕ) (a b no yes : ℝ) where
  l : ℕ
  nonempty : 0 < l
  length : l ≤ B
  paths : ℕ
  prior : Fin paths → ℝ
  prior_nonneg : ∀ i, 0 ≤ prior i
  left : Fin paths → Bool
  right : Fin paths → Bool
  response : Fin paths → Word l → ℝ
  positive : ∀ i x, 0 ≤ response i x
  mixture : Fin paths → Word l → ℝ
  nonnegative : ∀ i x, 0 ≤ mixture i x
  sum_mass : ∀ i, ∑ x, mixture i x = bridgeMass a b l (left i) (right i)
  total : no+yes = ∑ i, prior i * ∑ x, mixture i x * response i x
  marked : yes = ∑ i, prior i *
    (allBad a b l (left i) (right i) * ((∑ x, response i x)/2^l))

/-- Posterior lower bound in a form valid at zero-mass histories. -/
theorem posterior {B : ℕ} {u v : ℝ} (H : Chain a b) (P : Bridge B a b u v) :
    markRate a b B * (u+v) ≤ v := by
  refine le_trans ?_ P.marked.ge
  rw [P.total,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (P.prior_nonneg i)
  have hle : (∑ x, P.mixture i x * P.response i x) ≤ ∑ x, P.response i x := by
    apply sum_le_sum
    intro x _
    have hu := single_le_sum (f := P.mixture i) (fun y _ => P.nonnegative i y) (mem_univ x)
    rw [P.sum_mass] at hu
    exact mul_le_of_le_one_left (P.positive i x) (hu.trans (bridge_mass_bound H _ _ _))
  refine le_trans (mul_le_mul_of_nonneg_left hle (mark_positive H B).le) ?_
  have hh := mark_bound H P.nonempty P.length (P.left i) (P.right i)
  have hpos : 0 ≤ ∑ x, P.response i x := sum_nonneg (fun x _ => P.positive i x)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hpos]

variable {D : Type*} [DecidableEq D]

def ConditionalMark (w : Marks D → ℝ) (r : ℝ) :=
  ∀ i z, z i = false → r*(w z + w (flip i z)) ≤ w (flip i z)

theorem chain_marks {B : ℕ} {w : Marks D → ℝ} (H : Chain a b)
    (h : ∀ i z, z i = false → Nonempty (Bridge B a b (w z) (w (flip i z)))) :
    ConditionalMark w (markRate a b B) := by
  intro i z hz
  obtain ⟨P⟩ := h i z hz
  exact posterior H P

theorem ConditionalMark.odds {w : Marks D → ℝ} {r : ℝ} (hw : ∀ z, 0 ≤ w z)
    (hr : 0 ≤ r) (h : ConditionalMark w r) : Odds w r := by
  intro i z hz
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hw _)) hr) (h i z hz)

end Memory
end UniversalDistillation
