module

public import UniversalDistillation.GroupedVariance

/-!
# Assembling a deterministic output from repeated variable reports

The physical input to this lemma is a finite legal circuit with a fresh
random check. It succeeds on any correctable label that has a unique
syndrome in the list. We derive both the Kraft charge and the error
probability from that local condition.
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
variable {n a C : ℕ} (W : Repetition n a C)

def Repetition.bad (r : Fin W.leaves) (i : Copies n a) : ℝ :=
  if W.label r i = 0 then 0 else 1

def Repetition.errors (r : Fin W.leaves) := ∑ i, W.bad r i
def Repetition.bits (r : Fin W.leaves) := Prefix.length (W.q r) (W.label r)
abbrev Repetition.Words (r : Fin W.leaves) := ∀ i, Label (W.q r i)

def Repetition.pack (r : Fin W.leaves) : W.Words r ≃ Label (W.pairs r) :=
  Fintype.equivOfCardEq (by
    unfold Repetition.Words
    rw [Fintype.card_pi,Prefix.alphabet_size,Repetition.pairs]
    simp only [Prefix.alphabet_size,prod_pow_eq_pow_sum,Finset.mul_sum])

def Repetition.list (r : Fin W.leaves) (k s : ℕ) : Finset (W.Words r) :=
  univ.filter (fun v => Prefix.length (W.q r) v ≤ W.pairs r - k - s)

def Repetition.unique (r : Fin W.leaves) (k s : ℕ) (U : Shuffle (W.pairs r)) : Prop :=
  ∀ y ∈ W.list r k s, W.label r ≠ y →
    ¬nullSyndrome (W.pairs r - k) (U.perm (W.pack r (W.label r)) + U.perm (W.pack r y))

/-- The number of zero-length tiles also contributes to the prefix cost. -/
theorem Repetition.bit_bound (r : Fin W.leaves) :
    (W.bits r:ℝ) ≤ n*(a:ℝ) + 2*n*C*W.errors r := by
  have he (i : Copies n a) : (Prefix.bits (W.label r i):ℝ) ≤
      1 + 2*n*C*W.bad r i := by
    have h : (W.q r i:ℝ) ≤ n*(C:ℝ) := by exact_mod_cast W.cap r i
    unfold Prefix.bits Repetition.bad
    split
    · simp
    · push_cast
      linarith only [h]
  have hs := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at hs
  simpa only [Repetition.bits,Prefix.length,Repetition.errors,Copies,Nat.cast_sum,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_one] using hs

theorem Repetition.errors_nonnegative (r : Fin W.leaves) : 0 ≤ W.errors r := by
  exact sum_nonneg fun i _ => by unfold Repetition.bad; split <;> norm_num

variable {S : Type*} {M : Task S}

/-- Closure of the finite fixed protocol class under the prescribed
disjoint repetitions and fresh hash. The success clause has no average
or high-probability guarantee in it. -/
def Assembles (M : Task S) (x : S) (N : ℕ) : Prop :=
  ∀ k s : ℕ, ∃ (c : M.Code N k) (err : ∀ r, Shuffle (W.pairs r) → ℝ),
    M.err c x = (∑ r, W.μ r * ((∑ U, err r U) / Fintype.card (Shuffle (W.pairs r)))) ∧
    (∀ r U, err r U ≤ 1) ∧
    (∀ r U, k+s+W.bits r ≤ W.pairs r → W.unique r k s U → err r U = 0)

private theorem pay_list {k s : ℕ} (hs : 0 < s) (r : Fin W.leaves)
    (enough : k+s+W.bits r ≤ W.pairs r) (err : Shuffle (W.pairs r) → ℝ)
    (hu : ∀ U, err U ≤ 1) (hz : ∀ U, W.unique r k s U → err U = 0) :
    (∑ U, err U) / Fintype.card (Shuffle (W.pairs r)) ≤ 1/(2:ℝ)^s := by
  let L := W.list r k s
  let p := W.pack r
  let v := W.label r
  let q := fun (y : W.Words r) (U : Shuffle (W.pairs r)) =>
    if v = y then (0:ℝ) else collision (W.pairs r-k) (p v) (p y) U
  have ht (y : W.Words r) (U : Shuffle (W.pairs r)) : 0 ≤ q y U := by
    unfold q collision hit
    split_ifs <;> norm_num
  have hp : 0 < W.pairs r := by omega
  have hc (U : Shuffle (W.pairs r)) : err U ≤ ∑ y ∈ L, q y U := by
    by_cases he : W.unique r k s U
    · exact (hz U he).trans_le (sum_nonneg (fun y _ => ht y U))
    unfold Repetition.unique at he
    push Not at he
    obtain ⟨y,hy,hy',hcol⟩ := he
    have hh := single_le_sum (f := fun z => q z U) (fun z _ => ht z U) hy
    refine (hu U).trans ?_
    simpa [q,p,v,hy',collision,hit,hcol,L] using hh
  have hs' : W.pairs r-k ≤ W.pairs r := Nat.sub_le _ _
  have he : (2:ℝ)^(W.pairs r-k-s) ≤ 1/(2:ℝ)^s*2^(W.pairs r-k) := by
    rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add,
      Nat.sub_add_cancel (by omega)]
  have hlen := Prefix.list_error (W.q r) (W.pairs r-k-s) L
    (fun y hy => (mem_filter.mp hy).2) hp hs' he
  refine le_trans ?_ hlen
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun U _ => hc U))
    (Nat.cast_nonneg _)) ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const,div_eq_mul_inv,Finset.sum_mul]
  apply sum_le_sum
  intro y _
  rw [← div_eq_mul_inv]
  by_cases hy : v = y
  · simp only [q,hy,↓reduceIte,sum_const_zero,zero_div]
    have h0 {j : ℕ} : 0 ≤ (2:ℝ)^j-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    exact div_nonneg h0 h0
  · simp only [q,hy,↓reduceIte]
    exact (collision_exact hp hs' (p.injective.ne hy)).le

/-- For each tile the probability of a nonzero label is at most H.
No independence is used in controlling their number. -/
def Repetition.reliable (H : ℝ) : Prop :=
  ∀ i, (∑ r, W.μ r*W.bad r i) ≤ H

private theorem error_mean {H : ℝ} (h : W.reliable H) :
    (∑ r, W.μ r*W.errors r) ≤ (n*(a:ℝ))*H := by
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,nsmul_eq_mul,card_univ,sum_comm] at hh
  simpa only [Repetition.errors,Copies,Finset.mul_sum,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul] using hh

private theorem enough_pairs {k s : ℕ} {τ z d : ℝ} (hn : 0 < n) (ha : 0 < a)
    (budget : (k:ℝ)+s+(n*(a:ℝ))*(1+2*n*C*τ) ≤ n*(n*(a:ℝ))*(z-d))
    (r : Fin W.leaves) (he : W.errors r ≤ n*(a:ℝ)*τ) (hv : z-d ≤ W.average r) :
    k+s+W.bits r ≤ W.pairs r := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have ha' := Nat.cast_pos (α := ℝ) |>.mpr ha
  rw [Repetition.average,le_div_iff₀' (by positivity)] at hv
  have hc := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(n:ℝ)*C by positivity)
  have hh : (k:ℝ)+s+W.bits r ≤ W.pairs r := by
    linarith only [hc,hv,budget,W.bit_bound r]
  exact_mod_cast hh

/-- A single finite reduction. The first error term is the measured
variance, the second comes from the number of bad tiles, and the third
pays for a fresh hash with s surplus bits. -/
theorem assemble_fixed {N k s : ℕ} {H τ z d : ℝ} {x : S}
    (run : Assembles W M x N) (hn : 0 < n) (ha : 0 < a) (hs : 0 < s)
    (hτ : 0 < τ) (hd : 0 < d) (good : W.reliable H)
    (budget : (k:ℝ)+s+(n*(a:ℝ))*(1+2*n*C*τ) ≤ n*(n*(a:ℝ))*(z-d)) :
    ∃ c : M.Code N k, M.err c x ≤ W.variance z/d^2 + H/τ + 1/(2:ℝ)^s := by
  obtain ⟨c,err,he,h1,h0⟩ := run k s
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have ha' := Nat.cast_pos (α := ℝ) |>.mpr ha
  have hpoint (r : Fin W.leaves) :
      ((∑ U, err r U) / Fintype.card (Shuffle (W.pairs r))) ≤
      (W.average r-z)^2/d^2 + W.errors r/(n*(a:ℝ)*τ) + 1/(2:ℝ)^s := by
    have hl : (∑ U, err r U) / Fintype.card (Shuffle (W.pairs r)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hh := sum_le_sum (s := univ) (fun U _ => h1 r U)
      simpa using hh
    have herr := W.errors_nonnegative r
    by_cases hv : z-d ≤ W.average r
    · by_cases hb : W.errors r ≤ n*(a:ℝ)*τ
      · have hbit := enough_pairs W hn ha budget r hb hv
        refine (pay_list W hs r hbit (err r) (h1 r) (fun U => h0 r U hbit)).trans ?_
        exact le_add_of_nonneg_left (by positivity)
      · have he' : 1 ≤ W.errors r/(n*(a:ℝ)*τ) :=
          (one_le_div (by positivity)).mpr (le_of_not_ge hb)
        exact hl.trans ((he'.trans (le_add_of_nonneg_left (by positivity))).trans
          (le_add_of_nonneg_right (by positivity)))
    · have hv' : 1 ≤ (W.average r-z)^2/d^2 :=
        (one_le_div (by positivity)).mpr (by nlinarith only [hd,not_le.mp hv])
      exact hl.trans ((hv'.trans (le_add_of_nonneg_right (by positivity))).trans
        (le_add_of_nonneg_right (by positivity)))
  refine ⟨c,he.trans_le (le_trans (sum_le_sum (fun r _ =>
    mul_le_mul_of_nonneg_left (hpoint r) (W.positive r))) ?_)⟩
  simp only [mul_add,sum_add_distrib,div_eq_mul_inv,← mul_assoc,one_mul]
  simp only [← Finset.sum_mul,W.total,one_mul]
  have hm : (∑ r, W.μ r*W.errors r)/(n*(a:ℝ)*τ) ≤ H/τ := by
    rw [div_le_div_iff₀ (by positivity) hτ]
    linarith only [mul_le_mul_of_nonneg_right (error_mean W good) hτ.le]
  simp only [div_eq_mul_inv] at hm
  exact add_le_add (add_le_add le_rfl hm) le_rfl

end Delivery
end UniversalDistillation
