module

public import UniversalDistillation.TriggeredBound

/-!
# Rounding the online weights

The update is first normalized to total mass one. At integer resolution
P each next weight rounds its unnormalized proposed mass times P upward.
The path comparison and finite opportunity bounds use the same one-step
ratio inequality. Exact real updates correspond to zero rounding toll.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Rounded
open Finset Real Filter Online
open scoped Topology

variable {J : Type*} [Fintype J]

def gain (p x : J → ℝ) := ∑ j, p j*x j

def bump (p x : J → ℝ) (l : ℝ) (j : J) := p j*(1+l*x j)
def rounded (p x : J → ℝ) (l P : ℝ) (j : J) :=
  (⌈P*bump p x l j⌉₊:ℝ)

def update (p x : J → ℝ) (l P : ℝ) (j : J) :=
  rounded p x l P j / ∑ i, rounded p x l P i

theorem bump_total {p : J → ℝ} (hn : ∑ j, p j = 1) (x : J → ℝ) (l : ℝ) :
    ∑ j, bump p x l j = 1+l*gain p x := by
  unfold bump gain
  simp only [mul_add,mul_one,sum_add_distrib,hn]
  rw [Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem rounding_budget {p x : J → ℝ} {l P : ℝ}
    (hn : ∑ j, p j = 1) (hp : ∀ j, 0 ≤ p j) (hx : ∀ j, 0 ≤ x j)
    (hl : 0 ≤ l) (hP : 0 < P) :
    P*(1+l*gain p x) ≤ (∑ j, rounded p x l P j) ∧
      (∑ j, rounded p x l P j) ≤ P*(1+l*gain p x+Fintype.card J/P) := by
  constructor
  · rw [← bump_total hn x l,Finset.mul_sum]
    exact sum_le_sum fun j _ => Nat.le_ceil _
  · have h (j : J) : rounded p x l P j ≤ P*bump p x l j+1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hP.le
        (mul_nonneg (hp j) (add_nonneg zero_le_one (mul_nonneg hl (hx j)))))).le
    have hs := sum_le_sum (s := univ) (fun j _ => h j)
    rw [sum_add_distrib,← Finset.mul_sum,bump_total hn,sum_const,card_univ,
      nsmul_eq_mul,mul_one] at hs
    rw [mul_add P _ (_ / P),mul_div_cancel₀ _ hP.ne']
    exact hs

theorem rounded_step {p x : J → ℝ} {l P : ℝ}
    (hn : ∑ j, p j = 1) (hp : ∀ j, 0 ≤ p j) (hx : ∀ j, 0 ≤ x j)
    (hl : 0 ≤ l) (hP : 0 < P) (j : J) :
    bump p x l j ≤ update p x l P j*(1+l*gain p x+Fintype.card J/P) := by
  obtain ⟨hd,hu⟩ := rounding_budget hn hp hx hl hP
  have hg : 0 ≤ gain p x := sum_nonneg fun i _ => mul_nonneg (hp i) (hx i)
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ update p x l P j by
    unfold update rounded
    positivity)
  have ht : 0 < (∑ i, rounded p x l P i) := lt_of_lt_of_le (by positivity) hd
  have hl' : P*bump p x l j ≤ update p x l P j * (∑ i, rounded p x l P i) := by
    unfold update
    rw [div_mul_cancel₀ _ ht.ne']
    exact Nat.le_ceil _
  apply (mul_le_mul_iff_right₀ hP).mp
  linarith only [hl',hu']

/-- The invariant supplied by exact normalization (δ=0) or upward
rounding (δ=J/P). All scores are the nonnegative importance estimates. -/
structure Path (J : Type*) [Fintype J] (l A δ : ℝ) where
  p : ℕ → J → ℝ
  x : ℕ → J → ℝ
  positive : ∀ t j, 0 < p t j
  total : ∀ t, ∑ j, p t j = 1
  initial : ∀ j, p 0 j = 1/Fintype.card J
  bounds : ∀ t j, 0 ≤ x t j ∧ x t j ≤ A
  next : ∀ t j, bump (p t) (x t) l j ≤ p (t+1) j * (1+l*gain (p t) (x t)+δ)

variable {l A δ : ℝ} (R : Path J l A δ)

theorem Path.gain_nonnegative (t : ℕ) :
    0 ≤ gain (R.p t) (R.x t) :=
  sum_nonneg fun j _ => mul_nonneg (R.positive t j).le (R.bounds t j).1

private theorem potential (hl : 0 < l) (hδ : 0 ≤ δ) (t : ℕ) (j : J) :
    log (R.p t j) + (l*R.x t j-l^2*A^2) ≤
      log (R.p (t+1) j) + (l*gain (R.p t) (R.x t)+δ) := by
  have hx := R.bounds t j
  have hn := mul_nonneg hl.le hx.1
  have he : 0 < 1+l*R.x t j := by linarith only [hn]
  have hq : 0 < 1+l*gain (R.p t) (R.x t)+δ :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hl.le (R.gain_nonnegative t))) hδ
  have h := Real.log_le_log (mul_pos (R.positive t j) he) (R.next t j)
  rw [Real.log_mul (R.positive t j).ne' he.ne',Real.log_mul (R.positive (t+1) j).ne' hq.ne'] at h
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg l)
  linarith only [h,hs,Online.log_lower (show -(1/2) ≤ l*R.x t j by linarith only [hn]),
    Real.log_le_sub_one_of_pos hq]

/-- Rounding contributes mδ/l to the pathwise price. For l=1/(Au)
and P=(mJ)³ this is precisely Au m J/P. -/
theorem regret (hl : 0 < l) (hδ : 0 ≤ δ) (m : ℕ) (j : J) :
    (∑ t ∈ range m, R.x t j) - log (Fintype.card J)/l - m*l*A^2 - m*δ/l ≤
      ∑ t ∈ range m, gain (R.p t) (R.x t) := by
  have h (t : ℕ) : l*R.x t j - (l^2*A^2+δ) ≤ l*gain (R.p t) (R.x t) +
      (log (R.p (t+1) j)-log (R.p t j)) := by
    linarith only [potential R hl hδ t j]
  have hs := sum_le_sum (s := range m) (fun t _ => h t)
  rw [sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,card_range,
    sum_add_distrib,← Finset.mul_sum,sum_range_sub (fun t => log (R.p t j)),
    R.initial,one_div,Real.log_inv] at hs
  have hp : R.p m j ≤ 1 :=
    (single_le_sum (f := R.p m) (fun i _ => (R.positive m i).le) (mem_univ j)).trans_eq (R.total m)
  have hz := Real.log_nonpos (R.positive m j).le hp
  field_simp
  linarith only [hs,hz]

end Rounded
end UniversalDistillation
