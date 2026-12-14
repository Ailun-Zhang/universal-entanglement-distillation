module

public import UniversalDistillation.InstrumentRate
public import UniversalDistillation.MemoryUpper

/-!
# Variable-length group checks with a shared random prefix

Each candidate word y is tested only at depth c(y)+h, and only
if that depth leaves a positive output. A single random permutation
generates all prefixes, so the matches at different depths are dependent.
Kraft's inequality pays for their union.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Packet
open Finset Real Filter Online
open scoped Topology

open Hashing Pauli Delivery
variable {M : ℕ}

def falsePrefix (c : Label M → ℕ) (h : ℕ) (x : Label M) (U : Shuffle M) :=
  ∃ y, y ≠ x ∧ c y+h < M ∧ nullSyndrome (c y+h) (U.perm x + U.perm y)

instance (c : Label M → ℕ) (h : ℕ) (x : Label M) (U : Shuffle M) :
    Decidable (falsePrefix c h x U) := by unfold falsePrefix; infer_instance

/-- Under a fresh uniform permutation the first wrong match has
probability at most 2⁻ʰ. -/
theorem prefix_risk (c : Label M → ℕ) (h : ℕ) (x : Label M)
    (kraft : (∑ y, (1:ℝ)/2^(c y)) ≤ 1) :
    (∑ U : Shuffle M, if falsePrefix c h x U then (1:ℝ) else 0) /
      Fintype.card (Shuffle M) ≤ 1/(2:ℝ)^h := by
  let g := fun (y : Label M) (U : Shuffle M) =>
    if y ≠ x ∧ c y+h < M then collision (c y+h) x y U else (0:ℝ)
  have hg (y U) : 0 ≤ g y U := by unfold g collision hit; split_ifs <;> norm_num
  have hh (U : Shuffle M) :
      (if falsePrefix c h x U then (1:ℝ) else 0) ≤ ∑ y, g y U := by
    split
    next ht =>
      obtain ⟨y,hy,hs,hc⟩ := ht
      have he := single_le_sum (f := fun z => g z U) (fun z _ => hg z U) (mem_univ y)
      simpa [g,hy,hs,collision,hit,hc] using he
    next => exact sum_nonneg (fun y _ => hg y U)
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (fun U _ => hh U)) (Nat.cast_nonneg _)) ?_
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) kraft)
  rw [sum_comm,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
  apply sum_le_sum
  intro y _
  rw [← div_eq_mul_inv]
  by_cases hs : y ≠ x ∧ c y + h < M
  · simp only [g,ite_eq_left hs]
    have hp : 0 < M := (Nat.zero_le _).trans_lt hs.2
    refine (collision_exact hp hs.2.le (Ne.symm hs.1)).trans_le ?_
    refine (escape_bound hp hs.2.le).trans_eq ?_
    rw [pow_add]
    ring
  · simp only [g,hs,↓reduceIte,sum_const_zero,zero_div]
    positivity

/-- One group of b k-pair tiles, including b=0. The type of potential
records Ω may carry the whole trajectory of the frame. -/
structure Group (Ω : Type*) (k h : ℕ) where
  b : ℕ
  label : Ω → Pattern b k
  U : Ω → Shuffle (b*k)
  delivered : Ω → ℕ
  cap : ∀ w, delivered w ≤ b*k

variable {Ω : Type*} [Fintype Ω] {k h : ℕ} (G : Group Ω k h)

def Group.cost (y : Label (G.b*k)) :=
  Prefix.length (fun _ : Fin G.b => k) ((pack G.b k).symm y)

def Group.word (w : Ω) := pack G.b k (G.label w)
def Group.mistake (w : Ω) : Prop := falsePrefix G.cost h (G.word w) (G.U w)

instance (w : Ω) : Decidable (G.mistake w) := by unfold Group.mistake; infer_instance

def Group.bad (w : Ω) (i : Fin G.b) : ℝ := if G.label w i = 0 then 0 else 1

omit [Fintype Ω] in
theorem Group.length_eq (w : Ω) :
    (G.cost (G.word w):ℝ) = G.b + 2*k*(∑ i, G.bad w i) := by
  have hh (i : Fin G.b) : (Prefix.bits (G.label w i):ℝ) = 1 + 2*k*G.bad w i := by
    unfold Prefix.bits Group.bad
    split <;> push_cast <;> ring
  unfold Group.cost Group.word Prefix.length
  rw [Equiv.symm_apply_apply,Nat.cast_sum]
  simp only [hh,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,← Finset.mul_sum]

/-- Seed independence is local to the group. The frame can have
arbitrary dependence among its group labels. -/
def Group.fresh (μ : Ω → ℝ) :=
  ∀ f : Label (G.b*k) → Shuffle (G.b*k) → ℝ,
    (∑ w, μ w*f (G.word w) (G.U w)) =
    ∑ w, μ w*((∑ U, f (G.word w) U) / Fintype.card (Shuffle (G.b*k)))

theorem Group.mistake_bound (μ : Ω → ℝ) (hp : ∀ w, 0 ≤ μ w) (hn : ∑ w, μ w = 1)
    (hu : G.fresh μ) :
    (∑ w, μ w*(if G.mistake w then (1:ℝ) else 0)) ≤ 1/2^h := by
  have hc : (∑ y, (1:ℝ)/2^(G.cost y)) ≤ 1 := by
    rw [← Equiv.sum_comp (pack G.b k) (fun y => (1:ℝ)/2^(G.cost y))]
    simpa only [Group.cost,Equiv.symm_apply_apply] using
      (show (∑ x, (1:ℝ)/2^(Prefix.length (fun _ : Fin G.b => k) x)) ≤ 1 from
        Prefix.kraft (fun _ : Fin G.b => k))
  have he := hu (fun x U => if falsePrefix G.cost h x U then 1 else 0)
  have hsum : (∑ w, μ w*(1/(2:ℝ)^h)) = 1/2^h := by rw [← sum_mul,hn,one_mul]
  refine he.trans_le (le_trans (sum_le_sum ?_) hsum.le)
  exact fun w _ => mul_le_mul_of_nonneg_left (prefix_risk G.cost h (G.word w) hc) (hp w)

end Packet
end UniversalDistillation
