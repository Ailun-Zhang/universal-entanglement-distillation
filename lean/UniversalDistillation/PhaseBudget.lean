module

public import UniversalDistillation.Selection
public import Mathlib.Tactic.FieldSimp

/-!
# A joint budget for all output thresholds of a phase word

The functions F and h are the Bell pass and error masses at exact output
length y. All sums omit the zero output and stop at a fixed cap N. Internally
i ranges from 0 to N-1 and represents the positive threshold i+1.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset

def tail (N : ℕ) (F : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range N, if r ≤ j+1 then F (j+1) else 0

private theorem geometric (n : ℕ) : ∑ i ∈ range n, (2:ℝ)^i = 2^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

/-- Exact summation by parts, without any sign conditions. -/
theorem tail_identity (N : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ range N, (2:ℝ)^i * tail N F (i+1)) =
    ∑ j ∈ range N, ((2:ℝ)^(j+1)-1) * F (j+1) := by
  simp only [tail,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hf : {i ∈ range N | i+1 ≤ j+1} = range (j+1) := by
    ext i
    simp only [mem_filter,mem_range] at *
    omega
  simp only [mul_ite,mul_zero]
  rw [← Finset.sum_filter,hf,← Finset.sum_mul,geometric]

/-- A single error budget pays simultaneously for every threshold. -/
theorem joint_budget (N : ℕ) (F h : ℕ → ℝ) {ε : ℝ}
    (hsep : ∀ y, 1 ≤ y → y ≤ N → ((2:ℝ)^y-1)*F y ≤ h y)
    (hrisk : ∑ j ∈ range N, h (j+1) ≤ ε) :
    ∑ i ∈ range N, (2:ℝ)^i * tail N F (i+1) ≤ ε := by
  rw [tail_identity]
  refine le_trans (sum_le_sum ?_) hrisk
  exact fun j hj => hsep (j+1) (Nat.succ_pos _) (mem_range.mp hj)

variable {I : Type*} [Fintype I]

/-- Distinct positive threshold demands can be debited from the joint
budget even if the corresponding phase-source subclasses overlap. -/
theorem demand_budget {N : ℕ} {F : ℕ → ℝ} {ε : ℝ}
    (hn : ∀ y, 1 ≤ y → y ≤ N → 0 ≤ F y)
    (hb : ∑ i ∈ range N, (2:ℝ)^i * tail N F (i+1) ≤ ε)
    (r : I → ℕ) (T : I → ℝ) (hir : Function.Injective r)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ N) (ht : ∀ i, T i ≤ tail N F (r i)) :
    (∑ i, (2:ℝ)^(r i-1)*T i) ≤ ε := by
  let f := fun i : I => r i-1
  let g := fun t : ℕ => (2:ℝ)^t*tail N F (t+1)
  have hf (i : I) : f i + 1 = r i := Nat.sub_add_cancel (hr i).1
  have hi : Set.InjOn f (univ : Finset I) := by
    intro i _ j _ h
    exact hir (by rw [← hf i,← hf j,h])
  have hs : univ.image f ⊆ range N := by
    intro t hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr ((hf i).trans_le (hr i).2)
  have hg (t : ℕ) : 0 ≤ g t := by
    apply mul_nonneg (by positivity)
    apply sum_nonneg
    intro j hj
    split
    · exact hn (j+1) (Nat.succ_pos _) (mem_range.mp hj)
    · exact le_rfl
  refine le_trans ?_ hb
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := g) hs (fun t _ _ => hg t))
  rw [sum_image hi]
  apply sum_le_sum
  intro i _
  unfold g
  rw [hf]
  exact mul_le_mul_of_nonneg_left (ht i) (by positivity)

/-- If demands have a common gap g at levels r_i = u_i - g, the number
of levels enforces 2^(g+1) ≥ c |I|. The conclusion does not use a union
bound over the source subclasses. -/
theorem common_gap {ε c : ℝ} (hε : 0 < ε)
    (r u : I → ℕ) (T : I → ℝ) (g : ℕ)
    (hr : ∀ i, 1 ≤ r i) (hu : ∀ i, u i = r i + g)
    (ht : ∀ i, c*ε/(2:ℝ)^(u i) ≤ T i)
    (hb : (∑ i, (2:ℝ)^(r i-1)*T i) ≤ ε) :
    c*Fintype.card I ≤ (2:ℝ)^(g+1) := by
  have h (i : I) : c*ε ≤ ((2:ℝ)^(r i-1)*T i)*2^(g+1) := by
    have he := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(u i))).mp (ht i)
    have hu' : u i = r i-1 + (g+1) := by
      have hh := hr i
      rw [hu]
      omega
    rw [hu',pow_add] at he
    exact he.trans_eq (by ring)
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul] at hh
  have hs := hh.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  apply (mul_le_mul_iff_left₀ hε).mp
  linarith only [hs]

end Phase
end UniversalDistillation
