module

public import UniversalDistillation.PhaseDecoder

/-!
# The phase profile in both directions

The forward implication takes the separability inequality on the uniform
phase mixture as input. The reverse construction uses one table for every
threshold. At exact output length y it discounts the desired pass mass by
1 - 2^(-y), converting the necessary budget into the sufficient one.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset Pauli

variable {K : ℕ} {ε : ℝ}

def average (g : Word K → ℕ → ℝ) (y : ℕ) : ℝ := (∑ w, g w y) / 2^K

def toll (y : ℕ) : ℝ := 1-1/(2:ℝ)^y

theorem toll_range (y : ℕ) : 0 ≤ toll y ∧ toll y ≤ 1 :=
  ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))),
    sub_le_self _ (by positivity)⟩

theorem toll_mono : Monotone toll := by
  intro a b h
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)) _

theorem toll_exact (y : ℕ) : (2:ℝ)^y * toll y = 2^y-1 := by
  unfold toll
  field_simp

/-- Distinct words carry equal weight in the separable phase mixture. -/
theorem averaged_risk {h : Word K → ℕ → ℝ}
    (hr : ∀ w, (∑ j ∈ range K, h w (j+1)) ≤ ε) :
    (∑ j ∈ range K, average h (j+1)) ≤ ε := by
  simp only [average,div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),sum_comm]
  have hh := sum_le_sum (s := univ) (fun w _ => hr w)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Word,Fintype.card_fun,
    Fintype.card_fin,Bit,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using hh

theorem phase_converse (g h : Word K → ℕ → ℝ)
    (hsep : ∀ y, 1 ≤ y → y ≤ K → ((2:ℝ)^y-1)*average g y ≤ average h y)
    (hr : ∀ w, (∑ j ∈ range K, h w (j+1)) ≤ ε) :
    (∑ i ∈ range K, (2:ℝ)^i*tail K (average g) (i+1)) ≤ ε :=
  joint_budget K (average g) (average h) hsep (averaged_risk hr)

def discount (g : Word K → ℕ → ℝ) (w : Word K) (i : Fin K) :=
  toll (i.val+1) * g w (i.val+1)

/-- The discounted proposal cost is exactly the joint tail cost. -/
theorem discounted_cost (g : Word K → ℕ → ℝ) :
    (∑ w, ∑ i, (2:ℝ)^(i.val+1)*discount g w i) =
    2^K*(∑ j ∈ range K, (2:ℝ)^j*tail K (average g) (j+1)) := by
  rw [tail_identity,Finset.sum_range,Finset.mul_sum,sum_comm]
  apply sum_congr rfl
  intro i _
  unfold discount average
  simp only [← mul_assoc,toll_exact,← Finset.mul_sum]
  field_simp

/-- A single construction works at every input and for every nonnegative
payoff. For an output of length y, the retained factor is (1-ε)(1-2^(-y)).
The risk bound applies to the entire Pauli alphabet. -/
theorem phase_profile (hK : 0 < K) (g : Word K → ℕ → ℝ)
    (hg : ∀ w y, 1 ≤ y → y ≤ K → 0 ≤ g w y)
    (hm : ∀ w, (∑ j ∈ range K, g w (j+1)) ≤ 1)
    (hb : (∑ i ∈ range K, (2:ℝ)^i*tail K (average g) (i+1)) ≤ ε) :
    (∀ x : Label K, decoderRisk (rows (discount g)) x ≤ ε) ∧
    ∀ (w : Word K) (u : Fin K → ℝ), (∀ i, 0 ≤ u i) →
      (1-ε)*(∑ i, toll (i.val+1)*g w (i.val+1)*u i) ≤
      earned (rows (discount g)) (0,w) (Fin.cases 0 u) := by
  apply phase_table hK
  · intro w i
    exact mul_nonneg (toll_range _).1 (hg w _ (Nat.succ_pos _) i.isLt)
  · intro w
    have h := hm w
    rw [Finset.sum_range] at h
    exact le_trans (sum_le_sum (fun i _ =>
      mul_le_of_le_one_left (hg w _ (Nat.succ_pos _) i.isLt) (toll_range _).2)) h
  · rw [discounted_cost]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

def atLeast (K r : ℕ) (i : Fin K) : ℝ := if r ≤ i.val+1 then 1 else 0

theorem simultaneous_tail (hK : 0 < K) (hε : ε ≤ 1) (g : Word K → ℕ → ℝ)
    (hg : ∀ w y, 1 ≤ y → y ≤ K → 0 ≤ g w y)
    (hm : ∀ w, (∑ j ∈ range K, g w (j+1)) ≤ 1)
    (hb : (∑ i ∈ range K, (2:ℝ)^i*tail K (average g) (i+1)) ≤ ε)
    (w : Word K) (r : ℕ) :
    (1-ε)*toll r*tail K (g w) r ≤
      earned (rows (discount g)) (0,w) (Fin.cases 0 (atLeast K r)) := by
  have hu (i : Fin K) : 0 ≤ atLeast K r i := by unfold atLeast; split <;> norm_num
  refine le_trans ?_ ((phase_profile hK g hg hm hb).2 w (atLeast K r) hu)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hε)
  rw [tail,Finset.sum_range,mul_sum]
  apply sum_le_sum
  intro i _
  unfold atLeast
  split
  next h =>
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (toll_mono h) (hg w _ (Nat.succ_pos _) i.isLt)
  next => simp

end Phase
end UniversalDistillation
