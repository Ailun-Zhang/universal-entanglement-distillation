module

public import UniversalDistillation.Instrument

/-!
# Packing demands across levels and delay classes

Several demands may concern the same output threshold. Their class
weights then have to fit under one pointwise unit budget. No restriction
connects class weights at different thresholds. A finite fractional
Neyman–Pearson inequality supplies a uniform reference cost for each
demand.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset

variable {K : ℕ} {ε : ℝ} {D : Type*} [Fintype D]

/-- Inclusive upper and lower likelihood ties. The reference test may
randomize arbitrarily on the cutoff set. -/
structure Ranked {X : Type*} (p a : X → ℝ) (l : ℝ) : Prop where
  positive : 0 < l
  upper : ∀ x, l < p x → a x = 1
  lower : ∀ x, p x < l → a x = 0

/-- Fractional ranking against the uniform word law. -/
theorem fractional_rank {X : Type*} [Fintype X] {p a f : X → ℝ} {l : ℝ}
    (ha : Ranked p a l) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h : (∑ x, p x*a x) ≤ ∑ x, p x*f x) : ∑ x, a x ≤ ∑ x, f x := by
  have he (x : X) : p x*f x - p x*a x ≤ l*f x - l*a x := by
    rcases lt_trichotomy (p x) l with hl | hl | hl
    · rw [ha.lower x hl]
      linarith only [mul_le_mul_of_nonneg_right hl.le (hf x).1]
    · rw [hl]
    · rw [ha.upper x hl]
      nlinarith only [hl,(hf x).2]
  have hs := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at hs
  exact (mul_le_mul_iff_right₀ ha.positive).mp (by linarith only [h,hs])

def bill (r : D → ℕ) (a : D → Word K → ℝ) (g : Word K → ℕ → ℝ) (i : D) :=
  (∑ w, a i w*tail K (g w) (r i))/(2:ℝ)^K

theorem average_tail (g : Word K → ℕ → ℝ) (t : ℕ) :
    (∑ w, tail K (g w) t)/(2:ℝ)^K = tail K (average g) t := by
  unfold tail average
  rw [sum_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  split <;> simp_all only [zero_mul,sum_const_zero]

private lemma group_levels (r : D → ℕ) (T : D → ℝ) (hr : ∀ i, 1 ≤ r i ∧ r i ≤ K) :
    (∑ i, (2:ℝ)^(r i-1)*T i) =
      ∑ j ∈ range K, (2:ℝ)^j * ∑ i ∈ univ with r i = j+1, T i := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s := range K)]
  apply sum_congr rfl
  intro i _
  have h := hr i
  rw [sum_eq_single (r i-1)]
  · rw [Nat.sub_add_cancel h.1]
    simp
  · intro j _ hj
    rw [ite_eq_right (by omega),mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem packed_budget (g : Word K → ℕ → ℝ) (r : D → ℕ) (a : D → Word K → ℝ)
    (hg : ∀ w y, 1 ≤ y → y ≤ K → 0 ≤ g w y)
    (hb : (∑ j ∈ range K, (2:ℝ)^j*tail K (average g) (j+1)) ≤ ε)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ K)
    (hp : ∀ t w, (∑ i ∈ univ with r i = t, a i w) ≤ 1) :
    (∑ i, (2:ℝ)^(r i-1)*bill r a g i) ≤ ε := by
  rw [group_levels r _ hr]
  refine le_trans (sum_le_sum ?_) hb
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← average_tail]
  simp only [bill,div_eq_mul_inv,← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  have ht : 0 ≤ tail K (g w) (j+1) := by
    apply sum_nonneg
    intro n hn
    split
    · exact hg w _ (Nat.succ_pos _) (mem_range.mp hn)
    · exact le_rfl
  refine le_trans ?_ (mul_le_of_le_one_left ht (hp (j+1) w))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [(mem_filter.mp hi).2]

variable {I : ℕ → Type*} [∀ y, Fintype (I y)]

/-- A finite minimax lower certificate. Rank tests may differ between
demands. The lower estimate on each reference size and the success mass
under each design distribution are the source-specific inputs. -/
theorem minimax_gap (M : Instrument K I) (hn : M.subnormalized)
    (hε : 0 < ε) (hb : M.risk ε) (r u : D → ℕ) (gap : ℕ) (c : ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ K) (hu : ∀ i, u i = r i + gap)
    (a p ref : D → Word K → ℝ) (l : D → ℝ)
    (ha : ∀ i w, 0 ≤ a i w ∧ a i w ≤ 1)
    (hp : ∀ t w, (∑ i ∈ univ with r i = t, a i w) ≤ 1)
    (hs : ∀ i, Ranked (p i) (ref i) (l i))
    (hc : ∀ i, c*ε/(2:ℝ)^(u i) ≤ (∑ w, ref i w)/2^K)
    (hd : ∀ i, (∑ w, p i w*ref i w) ≤
        ∑ w, p i w*(a i w*tail K (M.pass w) (r i))) :
    c*Fintype.card D ≤ (2:ℝ)^(gap+1) := by
  have hcost := packed_budget M.pass r a (fun w y _ _ => M.pass_nonnegative w y)
    (instrument_converse M hb) hr hp
  refine common_gap hε r u _ gap (fun i => (hr i).1) hu ?_ hcost
  intro i
  refine le_trans (hc i) (div_le_div_of_nonneg_right ?_ (by positivity))
  refine fractional_rank (hs i) ?_ (hd i)
  intro w
  have ht : 0 ≤ tail K (M.pass w) (r i) := by
    apply sum_nonneg
    intro n _
    split
    · exact M.pass_nonnegative _ _
    · exact le_rfl
  refine ⟨mul_nonneg (ha i w).1 ht,?_⟩
  refine le_trans (mul_le_of_le_one_left ht (ha i w).2) ?_
  refine le_trans (sum_le_sum ?_) (M.subprobability hn w)
  intro n _
  split
  · exact le_rfl
  · exact M.pass_nonnegative _ _

end Phase
end UniversalDistillation
