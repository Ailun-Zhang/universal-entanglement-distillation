module

public import UniversalDistillation.Masks

/-!
# Allowances, hashing and the unconditional error

All comparisons use exact real arithmetic. In particular the floor in the
allowance and the ceiling in the number of checks are part of the theorem.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace UniversalDistillation
open Real Finset Masks

def allowance (P : Plan) (n b : ℕ) (X ξ prior : ℝ) :=
  min n ⌊((b:ℝ)/P.rate) * (P.θ*X + log (1/(ξ*prior)))⌋₊

theorem allowance_crossing (P : Plan) {n b B : ℕ} (hb : 0 < b) (hn : B ≤ n)
    {X ξ prior : ℝ} (hξ : 0 < ξ) (hp : 0 < prior)
    (hbad : allowance P n b X ξ prior < B) :
    1 ≤ ξ*prior*exp (P.rate*((B:ℝ)/b) - P.θ*X) := by
  have hl := P.rate_pos
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  let t := ((b:ℝ)/P.rate) * (P.θ * X + log (1/(ξ*prior)))
  have hf : ⌊t⌋₊ < B := by
    by_contra! hc
    exact (not_lt_of_ge (le_min hn hc)) hbad
  have hc : t < B := by
    have h : (↑(⌊t⌋₊+1):ℝ) ≤ B := by exact_mod_cast hf
    push_cast at h
    exact (Nat.lt_floor_add_one t).trans_le h
  have hlog : log (1/(ξ*prior)) < P.rate*((B:ℝ)/b) - P.θ*X := by
    unfold t at hc
    field_simp at hc ⊢
    linarith only [hc]
  have he := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (by positivity),div_lt_iff₀' (mul_pos hξ hp)] at he
  exact he.le

/-- Standard probability for a fixed nonzero difference to survive all
binary checks, conditional on a fresh uniform isotropic subspace. -/
def escape (K s : ℕ) : ℝ :=
  ((2:ℝ)^(2*K-s)-1)/(2^(2*K)-1)

def checks (V η : ℝ) : ℕ := ⌈log (V/η) / log 2⌉₊

theorem escape_bound {K s : ℕ} (hk : 0 < K) (hs : s ≤ K) :
    escape K s ≤ 1/(2:ℝ)^s := by
  have h2 : (1:ℝ) < 2^(2*K) :=
    one_lt_pow₀ (by norm_num) (by omega)
  have h1 : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have he : (2:ℝ)^(2*K-s) * 2^s = 2^(2*K) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [escape, div_le_div_iff₀ (sub_pos.mpr h2) (by positivity)]
  linarith only [h1,he]

theorem checks_budget {V η : ℝ} (hv : 0 < V) (hη : 0 < η) :
    V / η ≤ (2:ℝ)^(checks V η) := by
  have hl : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
  exact (div_le_iff₀ hl).mp (Nat.le_ceil _)

theorem hash_payment {K : ℕ} {V η : ℝ} (hv : 0 < V) (hη : 0 < η)
    (hkeep : checks V η < K) : V * escape K (checks V η) ≤ η := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (escape_bound (by omega) hkeep.le) hv.le)
  rw [← mul_div_assoc, mul_one, div_le_iff₀' (by positivity)]
  exact (div_le_iff₀ hη).mp (checks_budget hv hη)

section Selection
variable {J : Type*} [Fintype J] {Z : J → Type*} [∀ j, Fintype (Z j)]

/-- A pathwise error charge under selection. The good paths pay only
their fraction of the shared hashing budget. -/
theorem risk_from_winner (p : J → ℝ) (S a e : ∀ j, Z j → ℝ) (bad : ∀ j, Z j → Bool)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    (hp : ∀ j, 0 ≤ p j) (ha : ∀ j z, 0 ≤ a j z)
    (ht : pooled a ≤ 1) (he : ∀ j z, e j z ≤ a j z)
    (hok : ∀ j z, bad j z = false → e j z ≤ η*a j z)
    (hb : ∀ j z, bad j z = true → 1 ≤ ξ*p j*exp (S j z))
    (hw : (∑ j, ∑ z, p j*exp (S j z)*a j z) ≤ 1) :
    pooled e ≤ ξ+η := by
  have h1 : pooled e ≤ ξ*(∑ j, ∑ z, p j*exp (S j z)*a j z) + η*pooled a := by
    unfold pooled
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    cases h : bad j z with
    | false =>
      refine (hok j z h).trans (le_add_of_nonneg_left ?_)
      exact mul_nonneg hξ (mul_nonneg (mul_nonneg (hp j) (exp_pos _).le) (ha j z))
    | true =>
      refine (he j z).trans ?_
      have hh := mul_le_mul_of_nonneg_right (hb j z h) (ha j z)
      linarith only [hh,mul_nonneg hη (ha j z)]
  exact h1.trans (add_le_add (mul_le_of_le_one_right hξ hw)
    (mul_le_of_le_one_right hη ht))

/-- A selector can use all training records. The score of the selected
code is computed from that code's own count and bad-label tally. -/
theorem selected_allowance (p : J → ℝ) (P : J → Plan) (n b B : ∀ j, Z j → ℕ)
    (X w a e : ∀ j, Z j → ℝ)
    {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 ≤ η)
    (hp : ∀ j, 0 < p j) (hp1 : (∑ j, p j) ≤ 1)
    (hb : ∀ j z, 0 < b j z) (hN : ∀ j z, B j z ≤ n j z)
    (ha : ∀ j z, 0 ≤ a j z ∧ a j z ≤ w j z)
    (ht : pooled a ≤ 1) (he : ∀ j z, e j z ≤ a j z)
    (hok : ∀ j z, B j z ≤ allowance (P j) (n j z) (b j z) (X j z) ξ (p j) →
      e j z ≤ η*a j z)
    (hm : ∀ j, (∑ z, exp ((P j).rate*((B j z:ℝ)/b j z) - (P j).θ * X j z) * w j z) ≤ 1) :
    pooled e ≤ ξ+η := by
  let S := fun j z => (P j).rate*((B j z:ℝ)/b j z) - (P j).θ*X j z
  let bad := fun j z => decide (allowance (P j) (n j z) (b j z) (X j z) ξ (p j) < B j z)
  have hw := winner p S w a (fun j => (hp j).le) hp1 (fun j z => (ha j z).2) hm
  refine risk_from_winner p S a e bad hξ.le hη (fun j => (hp j).le)
    (fun j z => (ha j z).1) ht he ?_ ?_ hw
  · intro j z h
    apply hok j z
    simpa [bad] using h
  · intro j z h
    apply allowance_crossing (P j) (hb j z) (hN j z) hξ (hp j)
    simpa [bad] using h
end Selection
end UniversalDistillation
