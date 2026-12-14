module

public import UniversalDistillation.ActivatedYield

/-!
# A single risk budget for direct and activated receivers

Each frame uses one receiver, distinguished after conditioning on
its history and selected arm but before the terminal verification seeds.
Unused packet locations can be filled with zero-weight trials.
The proof does not add the full error allowances of alternative arms.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Packet Memory Delivery
variable {P₀ : Type*} {D : Design} {T : Run D} (Q : Switch T)

/-- Zero-based even arms are fast. All direct-mode records use a fast
arm regardless of the unused random draw for the frozen weights. -/
def fast (t : ℕ) (v : Fin T.n) := Q.on t v = false ∨ (T.chosen t v).val%2 = 0
instance (t : ℕ) (v : Fin T.n) : Decidable (fast Q t v) := by unfold fast; infer_instance

def fastMass (t : ℕ) := ∑ v, if fast Q t v then T.μ v else 0

/-- Conditional packet errors for the two mutually exclusive modes of
a frame. Conditional laws can be defined arbitrarily on null events. -/
structure Checked (A : Growth) (N : ℕ) (Q : Switch T) (β : ℝ) where
  wrong : ℕ → Fin T.n → Bool
  direct : ℕ → Fin (A.fastCount N) → Portion (A.fastQ β N)
  learned : ℕ → Fin (A.menuCount N) → Portion (A.menuQ β N)
  direct_law : ∀ t, t < A.schedule.m N →
    (∑ v, if wrong t v = true ∧ fast Q t v then T.μ v else 0) ≤
      fastMass Q t * ∑ i, (direct t i).risk
  learned_law : ∀ t, t < A.schedule.m N →
    (∑ v, if wrong t v = true ∧ ¬fast Q t v then T.μ v else 0) ≤
      (1-fastMass Q t) * ∑ i, (learned t i).risk

private theorem per_mode (β : ℝ) {N m : ℕ} (hn : 0 < N) (hm : 0 < m)
    (k : ℕ) (parts : Fin k → Portion (bank β N m k)) :
    ∑ i, (parts i).risk ≤ budget β N / m := by
  have he := sum_le_sum (s := univ)
    (fun i _ => (parts i).safe (show 2 ≤ bank β N m k from le_max_left _ _))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he.trans (bank_risk β hn hm k)

theorem fast_mass_range (t : ℕ) : 0 ≤ fastMass Q t ∧ fastMass Q t ≤ 1 := by
  unfold fastMass
  constructor
  · apply sum_nonneg
    intro v _
    split
    · exact T.nonneg v
    · exact le_rfl
  · refine le_trans (sum_le_sum ?_) T.total.le
    intro v _
    split
    · exact le_rfl
    · exact T.nonneg v

variable {Q} {A : Growth} {N : ℕ} {β : ℝ} (V : Checked A N Q β)

def Checked.bad (v : Fin T.n) :=
  decide (∃ t ∈ range (A.schedule.m N), V.wrong t v = true)

def Checked.risk := ∑ v, if V.bad v then T.μ v else 0

theorem Checked.per_frame (hn : 0 < N) (t : ℕ) (ht : t < A.schedule.m N) :
    (∑ v, if V.wrong t v then T.μ v else 0) ≤ budget β N/A.schedule.m N := by
  have h := fast_mass_range Q t
  have h₁ := (V.direct_law t ht).trans (mul_le_mul_of_nonneg_left
    (per_mode β hn (A.schedule.m_pos N) _ (V.direct t)) h.1)
  have h₂ := (V.learned_law t ht).trans (mul_le_mul_of_nonneg_left
    (per_mode β hn (A.schedule.m_pos N) _ (V.learned t)) (sub_nonneg.mpr h.2))
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases he : fast Q t v <;> simp [he]

theorem Checked.safe (hn : 0 < N) : V.risk ≤ budget β N := by
  have h := sum_le_sum (s := range (A.schedule.m N)) (fun t ht =>
    V.per_frame hn t (mem_range.mp ht))
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _
    (Nat.cast_pos.mpr (A.schedule.m_pos N)).ne',sum_comm] at h
  refine le_trans ?_ h
  unfold Checked.risk
  apply sum_le_sum
  intro v _
  have hp (t : ℕ) (_ : t ∈ range (A.schedule.m N)) :
      (0:ℝ) ≤ if V.wrong t v then T.μ v else 0 := by
    split
    · exact T.nonneg _
    · exact le_rfl
  split
  next hbad =>
    obtain ⟨t,ht,he⟩ := of_decide_eq_true hbad
    simpa [he] using (single_le_sum hp ht)
  next => exact sum_nonneg hp

def Checked.crop (M : Delivery.Task P₀) (x : P₀) : Prop :=
  ∀ k, ∃ (c : M.Code N k) (loss : Fin T.n → ℝ),
    M.err c x = ∑ v, T.μ v * loss v ∧
    (∀ v, loss v ≤ 1) ∧ (∀ v, k ≤ Q.total v → V.bad v = false → loss v = 0)

theorem Checked.truncate {M : Delivery.Task P₀} {x : P₀} (hc : V.crop M x) (hN : 0 < N) (R : ℝ) :
    ∃ c : M.Code N ⌊(N:ℝ)*R⌋₊, M.err c x ≤ budget β N + Q.short N R := by
  obtain ⟨c,z,hz,h1,h0⟩ := hc ⌊(N:ℝ)*R⌋₊
  refine ⟨c,le_trans ?_ (add_le_add (V.safe hN) le_rfl)⟩
  rw [hz,Checked.risk,Switch.short,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have hp := T.nonneg v
  have hu := mul_le_of_le_one_right hp (h1 v)
  cases hv : V.bad v with
  | true =>
    simp only [↓reduceIte]
    split <;> linarith
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,zero_add]
    split
    · exact hu
    next hn =>
      have hk : ⌊(N:ℝ)*R⌋₊ ≤ Q.total v := Nat.floor_le_of_le (le_of_not_gt hn)
      rw [h0 v hk hv,mul_zero]

end Controller
end UniversalDistillation
