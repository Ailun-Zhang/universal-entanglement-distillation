module

public import UniversalDistillation.PhaseBudget
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A randomized output-length table

Each row independently draws one proposed output length, with zero reserved
for abstention. The two-coordinate calculation pays the error price
multiplicatively even for a very rare proposal at the true word.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T]

def mass (p : X → T → ℝ) (z : X → T) := ∏ i, p i (z i)

variable {p : X → T → ℝ}

omit [DecidableEq X] [Fintype T] in
theorem mass_nonneg (hp : ∀ i t, 0 ≤ p i t) (z : X → T) : 0 ≤ mass p z :=
  prod_nonneg (fun i _ => hp i (z i))

theorem mass_one (hn : ∀ i, ∑ t, p i t = 1) : ∑ z, mass p z = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : X => T) p
  simpa only [hn,prod_const_one,mass] using h.symm

omit [Fintype T] in
private lemma one_coordinate (x : X) (f : T → ℝ) (z : X → T) :
    (∏ i, if i = x then f (z i) else 1) = f (z x) := by simp

theorem marginal (hn : ∀ i, ∑ t, p i t = 1) (x : X) (f : T → ℝ) :
    (∑ z, mass p z * f (z x)) = ∑ t, p x t * f t := by
  let G := fun i t => p i t * (if i = x then f t else 1)
  have h (i : X) : (∑ t, G i t) = if i = x then (∑ t, p x t*f t) else 1 := by
    by_cases hi : i = x
    · simp [G,hi]
    · simp [G,hi,hn]
  have hp := Fintype.prod_sum (κ := fun _ : X => T) G
  simp only [h] at hp
  simp only [G,prod_mul_distrib,one_coordinate] at hp
  simpa [mass] using hp.symm

theorem independent (hn : ∀ i, ∑ t, p i t = 1) {x y : X} (hxy : x ≠ y)
    (f g : T → ℝ) :
    (∑ z, mass p z * f (z x) * g (z y)) =
    (∑ t, p x t*f t) * ∑ t, p y t*g t := by
  let G := fun i t => p i t * (if i = x then f t else 1) * (if i = y then g t else 1)
  have h (i : X) : (∑ t, G i t) =
      (if i = x then (∑ t, p x t*f t) else 1) * (if i = y then (∑ t, p y t*g t) else 1) := by
    by_cases hi : i = x
    · simp [G,hi,hxy]
    · by_cases hj : i = y
      · simp [G,hj,hxy.symm]
      · simp [G,hi,hj,hn]
  have hp := Fintype.prod_sum (κ := fun _ : X => T) G
  simp only [h] at hp
  simp only [G,prod_mul_distrib,one_coordinate] at hp
  simpa [mass] using hp.symm

/-- Extend any subprobability row on positive lengths 1,...,N by assigning
the residual probability to abstention. -/
def complete {N : ℕ} (a : Fin N → ℝ) : Fin (N+1) → ℝ :=
  Fin.cases (1 - ∑ i, a i) a

theorem complete_nonnegative {N : ℕ} {a : Fin N → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hm : (∑ i, a i) ≤ 1) (t : Fin (N+1)) : 0 ≤ complete a t := by
  refine Fin.cases ?_ ?_ t
  · exact sub_nonneg.mpr hm
  · intro i
    simpa [complete] using ha i

theorem complete_one {N : ℕ} (a : Fin N → ℝ) : (∑ t, complete a t) = 1 := by
  rw [Fin.sum_univ_succ]
  simp [complete]

def charge {N : ℕ} (t : Fin (N+1)) := if t.val = 0 then (0:ℝ) else 2^t.val

theorem complete_charge {N : ℕ} (a : Fin N → ℝ) :
    (∑ t, complete a t * charge t) = ∑ i, (2:ℝ)^(i.val+1) * a i := by
  rw [Fin.sum_univ_succ]
  simp [complete,charge,mul_comm]

end Phase
end UniversalDistillation
