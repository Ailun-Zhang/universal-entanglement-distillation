module

public import UniversalDistillation.Table

/-!
# Stopping at the first matching syndrome level

For a fixed proposal table and shuffle, candidates are tested in descending
order of their proposed yield. At a tie any fixed choice from the first
nonempty tier suffices. The input label x is used only in syndrome equality
tests. The proof evaluates this classical procedure on each fixed label.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset Pauli Hashing

variable {K : ℕ}

def matchesAt (x : Label K) (z : Table K) (S : Shuffle K) :=
  univ.filter (fun y => (z y).val ≠ 0 ∧
    nullSyndrome (K-(z y).val) (S.perm x + S.perm y))

def leaders (z : Table K) (m : Finset (Label K)) :=
  m.filter (fun y => ∀ w ∈ m, z w ≤ z y)

private lemma leaders_nonempty {z : Table K} {m : Finset (Label K)}
    (h : m.Nonempty) : (leaders z m).Nonempty := by
  obtain ⟨y,hy,hs⟩ := exists_max_image m z h
  exact ⟨y,mem_filter.mpr ⟨hy,hs⟩⟩

/-- Tie breaking depends only on the maximizers. -/
def pick (m : Finset (Label K)) : Option (Label K) :=
  if h : m.Nonempty then some (Classical.choose h.exists_mem) else none

def decode (x : Label K) (z : Table K) (S : Shuffle K) :=
  pick (leaders z (matchesAt x z S))

theorem decode_mem {x y : Label K} {z : Table K} {S : Shuffle K}
    (h : decode x z S = some y) :
    y ∈ matchesAt x z S ∧ ∀ w ∈ matchesAt x z S, z w ≤ z y := by
  unfold decode pick at h
  split at h
  next hn =>
    rw [← Option.some.inj h]
    exact mem_filter.mp (Classical.choose_spec hn.exists_mem)
  next => contradiction

theorem true_match (x : Label K) (z : Table K) (S : Shuffle K)
    (ht : (z x).val ≠ 0) : x ∈ matchesAt x z S := by
  exact mem_filter.mpr ⟨mem_univ _,ht,by rw [double_zero]; simp [nullSyndrome]⟩

theorem false_conflict {x y : Label K} {z : Table K} {S : Shuffle K}
    (h : decode x z S = some y) (hne : x ≠ y) : conflict x z S :=
  ⟨y,hne,(mem_filter.mp (decode_mem h).1).2⟩

theorem no_conflict {x : Label K} {z : Table K} {S : Shuffle K}
    (ht : (z x).val ≠ 0) (h : ¬conflict x z S) : decode x z S = some x := by
  have hn : (leaders z (matchesAt x z S)).Nonempty :=
    leaders_nonempty ⟨x,true_match x z S ht⟩
  cases hd : decode x z S with
  | none => simp [decode,pick,hn] at hd
  | some y =>
    have he : x = y := by
      by_contra hx
      exact h (false_conflict hd hx)
    rw [he]

def wrong (x : Label K) (z : Table K) (S : Shuffle K) : ℝ :=
  match decode x z S with
  | none => 0
  | some y => if x = y then 0 else 1

theorem wrong_le (x : Label K) (z : Table K) (S : Shuffle K) :
    wrong x z S ≤ bad x z S := by
  have hb : 0 ≤ bad x z S := by unfold bad; split <;> norm_num
  unfold wrong
  cases hd : decode x z S with
  | none => exact hb
  | some y =>
    by_cases h : x = y
    · simpa [h] using hb
    · simp [h,bad,false_conflict hd h]

variable {p : Rows K} {f : Length K → ℝ} {ε : ℝ}

def decoderRisk (p : Rows K) (x : Label K) :=
  (∑ S, ∑ z, mass p z*wrong x z S)/Fintype.card (Shuffle K)

def earned (p : Rows K) (x : Label K) (f : Length K → ℝ) :=
  (∑ S, ∑ z, mass p z*f (z x) * (if decode x z S = some x then 1 else 0)) /
    Fintype.card (Shuffle K)

theorem risk_le (hK : 0 < K) (hp : ∀ i t, 0 ≤ p i t)
    (hn : ∀ i, ∑ t, p i t = 1) (x : Label K)
    (budget : (∑ y, ∑ t, p y t*charge t) ≤ 2^K*ε) :
    decoderRisk p x ≤ ε := by
  refine le_trans ?_ (conflict_risk hK hp hn x budget)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum (fun S _ => sum_le_sum (fun z _ =>
    mul_le_mul_of_nonneg_left (wrong_le x z S) (mass_nonneg hp z)))

/-- The loss is multiplicative at the true word. The payoff can select
one exact positive length or an arbitrary tail of positive lengths. -/
theorem retain (hK : 0 < K) (hp : ∀ i t, 0 ≤ p i t)
    (hn : ∀ i, ∑ t, p i t = 1) (hf : ∀ t, 0 ≤ f t) (hf0 : f 0 = 0)
    (x : Label K) (budget : (∑ y, ∑ t, p y t*charge t) ≤ 2^K*ε) :
    (1-ε)*(∑ t, p x t*f t) ≤ earned p x f := by
  have h : (∑ t, p x t*f t) ≤ earned p x f + lost p x f := by
    rw [earned,lost,← add_div,le_div_iff₀ (by positivity),mul_comm _ (Fintype.card (Shuffle K) : ℝ),
      ← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro S _
    rw [← marginal hn x f,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have hm := mul_nonneg (mass_nonneg hp z) (hf (z x))
    by_cases ht : (z x).val = 0
    · have hz : z x = 0 := Fin.ext ht
      simp [hz,hf0]
    by_cases hb : conflict x z S
    · simp only [bad,ite_eq_left hb,mul_one]
      apply le_add_of_nonneg_left
      exact mul_nonneg hm (by split <;> norm_num)
    · simp [bad,hb,no_conflict ht hb]
  linarith only [h,weighted_conflict hK hp hn hf x budget]

abbrev Word (K : ℕ) := Fin K → Bit

/-- The table is supported on phase errors (0,w). All other words abstain. -/
def embed (a : Word K → Fin K → ℝ) (x : Label K) (i : Fin K) :=
  if x.1 = 0 then a x.2 i else 0

def rows (a : Word K → Fin K → ℝ) (x : Label K) := complete (embed a x)

theorem embedded_cost (a : Word K → Fin K → ℝ) :
    (∑ x : Label K, ∑ t, rows a x t * charge t) =
    ∑ w, ∑ i, (2:ℝ)^(i.val+1)*a w i := by
  simp only [rows,complete_charge]
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single (0 : Word K)]
  · simp [embed]
  · intro b _ hb
    simp [embed,hb]
  · simp

/-- A subprobability table on binary phase words suffices. The risk is
bounded at every Pauli input label, including those outside the phase
subspace. The gain statement holds for every nonnegative payoff on the
positive levels of each phase row. -/
theorem phase_table (hK : 0 < K) (a : Word K → Fin K → ℝ)
    (ha : ∀ w i, 0 ≤ a w i) (hm : ∀ w, (∑ i, a w i) ≤ 1)
    (budget : (∑ w, ∑ i, (2:ℝ)^(i.val+1)*a w i) ≤ 2^K*ε) :
    (∀ x : Label K, decoderRisk (rows a) x ≤ ε) ∧
    ∀ (w : Word K) (u : Fin K → ℝ), (∀ i, 0 ≤ u i) →
      (1-ε)*(∑ i, a w i*u i) ≤ earned (rows a) (0,w) (Fin.cases 0 u) := by
  have hp (x : Label K) (t : Length K) : 0 ≤ rows a x t := by
    apply complete_nonnegative _ _ t
    · intro i
      unfold embed
      split
      · exact ha _ _
      · exact le_rfl
    · by_cases h : x.1 = 0
      · simpa [embed,h] using hm x.2
      · simp [embed,h]
  have hn (x : Label K) := complete_one (embed a x)
  have hb := (embedded_cost a).trans_le budget
  refine ⟨fun x => risk_le hK hp hn x hb,?_⟩
  intro w u hu
  let v : Length K → ℝ := Fin.cases 0 u
  have hv (t : Length K) : 0 ≤ v t := by
    refine Fin.cases ?_ ?_ t
    · exact le_rfl
    · exact fun i => by simpa [v] using hu i
  have hh := retain hK hp hn hv rfl (0,w) hb
  rw [Fin.sum_univ_succ] at hh
  simpa [rows,embed,complete,v] using hh

end Phase
end UniversalDistillation
