module

public import UniversalDistillation.GateNoise

/-!
# Last unobservable Pauli faults on accepted pairs

The public history may be arbitrary before the final data component
of each error. A branch's remaining single-pair coincidences multiply.
The inequality uses unconditional joint success and failure masses.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace LastFault
open Finset Real Filter
open scoped Topology

/-- A leaf includes the two revealed register components, the previous
Bell word and any adaptive corrections. Conditional independence of the
remaining data errors across pairs is the channel assumption. -/
structure Records where
  leaves : ℕ
  mass : Fin leaves → ℝ
  nonnegative : ∀ h, 0 ≤ mass h
  length : Fin leaves → ℕ
  left : ∀ h, Fin (length h) → Four
  right : ∀ h, Fin (length h) → Four
  correction : ∀ h, Fin (length h) → Equiv.Perm Four

variable (T : Records) {f : ℝ}

def Records.pass (f : ℝ) (h : Fin T.leaves) :=
  ∏ i, coincidence f (T.left h i) (T.right h i) (T.correction h i)

def Records.risk (f : ℝ) :=
  ∑ h, T.mass h * (1 - T.pass f h)

def Records.good (f : ℝ) (k : ℕ) :=
  ∑ h, if k ≤ T.length h then T.mass h*T.pass f h else 0

theorem Records.pass_bound (h0 : 0 ≤ f) (h1 : f ≤ 1) (h : Fin T.leaves) :
    0 ≤ T.pass f h ∧ T.pass f h ≤ peak f ^ (T.length h) := by
  have hn (i : Fin (T.length h)) : 0 ≤ coincidence f (T.left h i)
      (T.right h i) (T.correction h i) := by
    exact sum_nonneg fun _ _ => mul_nonneg (hidden_nonnegative h0 h1 _ _)
      (hidden_nonnegative h0 h1 _ _)
  unfold Records.pass
  refine ⟨prod_nonneg (fun i _ => hn i),?_⟩
  have ht := Finset.prod_le_prod₀ (s := univ) (fun i _ => hn i)
    (fun i _ => most_likely f (T.left h i) (T.right h i) (T.correction h i))
  simpa only [prod_const,card_univ,Fintype.card_fin] using ht

theorem Records.good_nonnegative (h0 : 0 ≤ f) (h1 : f ≤ 1) (k : ℕ) :
    0 ≤ T.good f k := by
  unfold Records.good
  apply sum_nonneg
  intro h _
  split
  · exact mul_nonneg (T.nonnegative h) (T.pass_bound h0 h1 h).1
  · exact le_rfl

/-- A bound for every threshold of the random report simultaneously.
Abort records have length zero and an empty product of one. -/
theorem last_invisible (h0 : 0 ≤ f) (h1 : f ≤ 1) (k : ℕ) :
    T.good f k * (1/peak f^k-1) ≤ T.risk f := by
  obtain ⟨hp,hp'⟩ := peak_range h0 h1
  rw [Records.good,Records.risk,Finset.sum_mul]
  apply sum_le_sum
  intro h _
  obtain ⟨hs,hs'⟩ := T.pass_bound h0 h1 h
  have hm := T.nonnegative h
  split
  next hk =>
    have hu := hs'.trans (pow_le_pow_of_le_one hp.le hp' hk)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hm
    rw [mul_sub,← mul_div_assoc,mul_one]
    exact sub_le_sub ((div_le_one (by positivity)).mpr hu) le_rfl
  next =>
    rw [zero_mul]
    exact mul_nonneg hm (sub_nonneg.mpr (hs'.trans (pow_le_one₀ hp.le hp')))

private theorem power_bound {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (k : ℕ) :
    (k:ℝ)*(1-p) ≤ 1/p^k - 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h0 := (one_le_div (pow_pos hp (k+1))).mpr (pow_le_one₀ hp.le hp' (n := k+1))
    have hstep := le_mul_of_one_le_right (sub_nonneg.mpr hp') h0
    have hid : 1/p^k + (1-p) * (1/p^(k+1)) = 1/p^(k+1) := by
      rw [pow_succ]
      field_simp
      ring
    rw [Nat.cast_succ]
    linarith only [ih,hstep,hid]

theorem linear_limit (h0 : 0 ≤ f) (h1 : f ≤ 1) (k : ℕ) :
    T.good f k * (k*(2*f/5)) ≤ T.risk f := by
  obtain ⟨hp,hp'⟩ := peak_range h0 h1
  refine le_trans ?_ (last_invisible T h0 h1 k)
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (peak_error h1) (Nat.cast_nonneg _)).trans
      (power_bound hp hp' _)) (T.good_nonnegative h0 h1 k)

/-- The example uses f per local gate, a 99% joint target and N=1024. -/
theorem example_160 (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (hg : 99/100 ≤ T.good f 160) (he : T.risk f ≤ 1/(1024:ℝ)^2) :
    f < 15052/(10:ℝ)^12 := by
  have ht := (linear_limit T h0 h1 160).trans he
  have hn := mul_le_mul_of_nonneg_right hg (show 0 ≤ (160:ℝ)*(2*f/5) by positivity)
  norm_num at ht hn ⊢
  linarith only [ht,hn]

end LastFault
end UniversalDistillation
