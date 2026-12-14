module

public import UniversalDistillation.Portfolio
public import UniversalDistillation.Pivot

/-!
# Final verification at the individual frame and over the entire run

The label entering one verification may already include the result of
arbitrary earlier quantum operations. Either the sequential pivot
experiment or a uniform symplectic shuffle is drawn after the label
is fixed. Across frames the proof uses a union bound on the same path space.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open Pauli Hashing

/-- Unnormalized weights of pre-verification records, each with its own
input length and Bell label. The actual error probability can be smaller
than the collision indicator because only unmeasured pairs remain. -/
structure Check (s : ℕ) where
  n : ℕ
  μ : Fin n → ℝ
  size : Fin n → ℕ
  label : ∀ i, Label (size i)
  error : ∀ i, Shuffle (size i) → ℝ
  nonnegative : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i ≤ 1
  bounded : ∀ i U, error i U ≤ 1
  sound : ∀ i U, s ≥ size i ∨ label i = 0 ∨
    ¬nullSyndrome s (U.perm (label i)) → error i U = 0

def Check.risk {s : ℕ} (C : Check s) :=
  ∑ i, C.μ i * ((∑ U, C.error i U) / Fintype.card (Shuffle (C.size i)))

theorem Check.safe {s : ℕ} (C : Check s) : C.risk ≤ 1/(2:ℝ)^s := by
  have h (i : Fin C.n) : (∑ U, C.error i U) / Fintype.card (Shuffle (C.size i)) ≤
      1/(2:ℝ)^s := by
    by_cases htriv : s ≥ C.size i ∨ C.label i = 0
    · have hz (U : Shuffle (C.size i)) : C.error i U = 0 :=
        C.sound i U (by rcases htriv with ht | ht; exact Or.inl ht; exact Or.inr (Or.inl ht))
      simp only [hz,sum_const_zero,zero_div]
      positivity
    obtain ⟨hs,hl⟩ := not_or.mp htriv
    have hp : 0 < C.size i := by omega
    have hs' : s ≤ C.size i := by omega
    refine le_trans ?_ ((escape_exact hp hs' hl).trans_le (escape_bound hp hs'))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro U _
    unfold hit
    split
    · exact C.bounded _ _
    next hn => exact (C.sound i U (Or.inr (Or.inr hn))).le
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) C.mass)
  rw [Finset.sum_mul,Check.risk]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (C.nonnegative i))

variable {D : Design} {s : ℕ} {T : Run D}

/-- Each frame has the marginal error law of a fresh verification.
An underlying leaf can encode all ideal final Bell outcomes. -/
structure Verified (T : Run D) (s : ℕ) where
  wrong : ℕ → Fin T.n → Bool
  fresh : ∀ t, t < D.m →
    (∃ C : Check s, (∑ w, if wrong t w then T.μ w else 0) = C.risk) ∨
    (∃ C : Pivot.Verification s, (∑ w, if wrong t w then T.μ w else 0) = C.risk)

def Verified.bad (V : Verified T s) (w : Fin T.n) :=
  decide (∃ t ∈ range D.m, V.wrong t w = true)

def Verified.risk (V : Verified T s) :=
  ∑ w, if V.bad w then T.μ w else 0

theorem Verified.run_bound (V : Verified T s) : V.risk ≤ D.m * (1/(2:ℝ)^s) := by
  have h (t : ℕ) (ht : t ∈ range D.m) :
      (∑ w, if V.wrong t w then T.μ w else 0) ≤ 1/(2:ℝ)^s := by
    rcases V.fresh t (mem_range.mp ht) with ⟨C,hc⟩ | ⟨C,hc⟩
    · exact hc.trans_le C.safe
    · exact hc.trans_le C.safe
  have hb := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at hb
  refine le_trans ?_ hb
  unfold Verified.risk
  apply sum_le_sum
  intro w _
  have hp (t : ℕ) (_ : t ∈ range D.m) :
      (0:ℝ) ≤ if V.wrong t w then T.μ w else 0 := by
    split
    · exact T.nonneg w
    · exact le_rfl
  split
  next hv =>
    obtain ⟨t,ht,he⟩ := of_decide_eq_true hv
    simpa [he] using single_le_sum hp ht
  next => exact sum_nonneg hp

variable {S : Type*} {M : Task S} {P : Portfolio M}

theorem all_input_bound (N : ℕ) (hN : 0 < N) {T : Run (P.design N)}
    (V : Verified T (P.clock.s N)) : V.risk ≤ 1/(N:ℝ)^2 :=
  V.run_bound.trans (P.clock.risk hN)

/-- The fixed protocol class allows discarding extra pairs and padding.
A perfect report at a sufficient length stays perfect on truncation.
This single-length closure property is independent of any limiting rate. -/
def CanCrop (M : Task S) (x : S) (N : ℕ) (V : Verified T s) : Prop :=
  ∀ k, ∃ (c : M.Code N k) (loss : Fin T.n → ℝ),
    M.err c x = ∑ w, T.μ w * loss w ∧
    (∀ w, loss w ≤ 1) ∧ (∀ w, k ≤ T.Y w → V.bad w = false → loss w = 0)

theorem crop_bound {x : S} {N : ℕ} {V : Verified T s} (h : CanCrop M x N V)
    (R : ℝ) : ∃ c : M.Code N ⌊(N:ℝ)*R⌋₊,
      M.err c x ≤ V.risk + T.short N R := by
  obtain ⟨c,z,hz,h1,h0⟩ := h ⌊(N:ℝ)*R⌋₊
  refine ⟨c,?_⟩
  rw [hz,Verified.risk,Run.short,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hp := T.nonneg w
  have hu := mul_le_of_le_one_right hp (h1 w)
  cases hv : V.bad w with
  | true =>
    simp only [↓reduceIte]
    split <;> linarith
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,zero_add]
    split
    · exact hu
    next hn =>
      have hk : ⌊(N:ℝ)*R⌋₊ ≤ T.Y w := Nat.floor_le_of_le (le_of_not_gt hn)
      rw [h0 w hk hv,mul_zero]

end Delivery
end UniversalDistillation
