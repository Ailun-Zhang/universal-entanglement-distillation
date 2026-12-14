module

public import UniversalDistillation.Azuma
public import UniversalDistillation.Feedback
public import UniversalDistillation.Prefix

/-!
# Online yield and finite-horizon risk

The predictor and data rewards are different random variables. The decoder
uses only the predictor. The proof compares their sums by a history-wise
martingale certificate, then pays the list collision bound for each label.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace UniversalDistillation
namespace Online
open Finset Real

def output (M : ℕ) (Z η : ℝ) := min M ⌊Z - log (1/η)/log 2⌋₊

theorem output_budget {M : ℕ} {Z η : ℝ} (hz : Z ≤ M)
    (hη : 0 < η) (hy : 0 < output M Z η) :
    (2:ℝ)^⌊(M:ℝ)-Z⌋₊ ≤ η*2^(M-output M Z η) := by
  have hf := Nat.floor_le (sub_nonneg.mpr hz)
  have hi : (output M Z η : ℝ) ≤ Z - log (1/η)/log 2 := by
    unfold output at hy ⊢
    have hpos := (lt_min_iff.mp hy).2
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (Nat.pos_of_floor_pos hpos).le)
  have hM : output M Z η ≤ M := min_le_left _ _
  have hl : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  rw [one_div,Real.log_inv] at hi
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    Real.log_mul hη.ne' (by positivity),Real.log_pow,Nat.cast_sub hM]
  have hj := mul_le_mul_of_nonneg_right hf hl.le
  field_simp at hi
  linarith only [hi,hj]

section Labels
variable {I : Type*} [Fintype I] [DecidableEq I]

def candidates (k : I → ℕ) (M : ℕ) (Z : ℝ) :=
  Finset.univ.filter (fun v : ∀ i, Pauli.Label (k i) => (Prefix.length k v:ℝ) + Z ≤ M)

/-- The only decoder hypothesis. When the actual label is in the prescribed
list, the fresh uniform hash has at most the standard union-bound error.
On an abort the error mass vanishes. -/
def fresh (k : I → ℕ) (v : ∀ i, Pauli.Label (k i)) (M : ℕ)
    (Z η mass err : ℝ) : Prop :=
  let Y := output M Z η
  if Y = 0 then err = 0 else
    v ∈ candidates k M Z → err ≤ mass*((candidates k M Z).card * escape M (M-Y))

theorem fresh_bound {k : I → ℕ} {v : ∀ i, Pauli.Label (k i)}
    {M : ℕ} {Z η mass err : ℝ}
    (hf : fresh k v M Z η mass err) (hη : 0 < η) (hm : 0 ≤ mass)
    (hgood : (Prefix.length k v:ℝ) + Z ≤ M) : err ≤ η*mass := by
  have hn : Z ≤ (M:ℝ) := by linarith only [hgood, Nat.cast_nonneg (α := ℝ) (Prefix.length k v)]
  unfold fresh at hf
  dsimp only at hf
  split at hf
  · exact hf.trans_le (mul_nonneg hη.le hm)
  next hy =>
    have hy' := Nat.pos_of_ne_zero hy
    have hY : output M Z η ≤ M := min_le_left _ _
    have hv : v ∈ candidates k M Z := mem_filter.mpr ⟨mem_univ v,hgood⟩
    rw [mul_comm η]
    refine (hf hv).trans (mul_le_mul_of_nonneg_left ?_ hm)
    refine Prefix.list_error k ⌊(M:ℝ)-Z⌋₊ _ ?_ (hy'.trans_le hY) (Nat.sub_le _ _)
      (output_budget hn hη hy')
    intro u hu
    exact Nat.le_floor (le_sub_iff_add_le.mpr (mem_filter.mp hu).2)
end Labels

variable {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H]
    {μ : Ω → ℝ} {h : ℕ → Ω → H} {y : ℕ → H → ℝ}
    {I : Ω → Type*} [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)]

def certificate (g : ℕ → Ω → ℝ) (L A ξ : ℝ) (m : ℕ) (w : Ω) :=
  L*(cumulative g m w - A*Real.sqrt (2*m*log (1/ξ)))

/-- Online risk from martingale calibration, integer prefix lengths, and
a fresh hash. g is the predictable-policy score evaluated on the test
estimates and r is the realized virtual data reward. -/
theorem online_error (g r : ℕ → Ω → ℝ) (e : Ω → ℝ)
    (k : ∀ w, I w → ℕ) (v : ∀ w i, Pauli.Label (k w i))
    (M : Ω → ℕ) {m : ℕ} {A L η ξ : ℝ} (hm : 0 < m) (ha : 0 < A) (hl : 0 < L)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hη : 0 < η)
    (law : History μ (fun t w => g t w - r t w) h y A)
    (he : ∀ w, e w ≤ μ w)
    (hr : ∀ w, L*cumulative r m w = M w - (Prefix.length (k w) (v w):ℝ))
    (hf : ∀ w, fresh (k w) (v w) (M w) (certificate g L A ξ m w) η (μ w) (e w)) :
    (∑ w, e w) ≤ ξ + η := by
  have ht := azuma law hm ha hξ hξ1
  have hη' : η*(∑ w, μ w) ≤ η := by rw [law.total, mul_one]
  refine le_trans ?_ (add_le_add ht hη')
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro w _
  split
  · exact (he w).trans (le_add_of_nonneg_right (mul_nonneg hη.le (law.nonneg w)))
  next hbad =>
    rw [zero_add]
    refine fresh_bound (hf w) hη (law.nonneg w) ?_
    have hs := mul_lt_mul_of_pos_left (not_le.mp hbad) hl
    simp only [cumulative, Finset.sum_sub_distrib] at hs
    have hh := hr w
    unfold certificate cumulative at *
    linarith only [hs,hh]

end Online
end UniversalDistillation
