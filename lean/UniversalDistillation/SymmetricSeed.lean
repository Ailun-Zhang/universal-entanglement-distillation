module

public import UniversalDistillation.Pivot

/-!
# Random symmetric shear on the retained pivot register

For any nonzero X component u and target y, choose j with uⱼ=1. Over
the binary field, eⱼyᵀ + yeⱼᵀ + (u·y)eⱼeⱼᵀ is a symmetric preimage
of y. Translation by this preimage is a permutation of all symmetric
seeds. The same counting argument handles products of data Paulis.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Stream
open Finset Real Filter
open scoped Topology

open Pauli Hashing
abbrev Bits (s : ℕ) := Fin s → Bit

structure Seed (s : ℕ) where
  entry : Fin s → Fin s → Bit
  symm : ∀ i j, entry i j = entry j i

variable {s k : ℕ}

private theorem twice (x : Bit) : x+x = 0 := by fin_cases x <;> decide

theorem Seed.extensional {S T : Seed s} (h : ∀ i j, S.entry i j = T.entry i j) : S = T := by
  have hh := funext fun i => funext (h i)
  cases S
  cases T
  congr

instance : Fintype (Seed s) := Fintype.ofInjective Seed.entry
  (fun _ _ h => Seed.extensional fun i j => congrFun (congrFun h i) j)
instance : Nonempty (Seed s) := ⟨⟨fun _ _ => 0,fun _ _ => rfl⟩⟩

def action (S : Seed s) (u : Bits s) : Bits s := fun i => ∑ j, S.entry i j*u j

def offsetSeed (T S : Seed s) : Seed s where
  entry i j := S.entry i j + T.entry i j
  symm i j := by rw [S.symm i j,T.symm i j]

def translation (T : Seed s) : Equiv.Perm (Seed s) where
  toFun := offsetSeed T
  invFun := offsetSeed T
  left_inv S := by
    apply Seed.extensional
    intro i j
    simp [offsetSeed,add_assoc,twice]
  right_inv S := by
    apply Seed.extensional
    intro i j
    simp [offsetSeed,add_assoc,twice]

private theorem translation_action (T S : Seed s) (u : Bits s) :
    action (translation T S) u = action S u + action T u := by
  funext i
  simp [action,translation,offsetSeed,add_mul,sum_add_distrib]

def basis (j i : Fin s) : Bit := if i = j then 1 else 0

def preimage (u y : Bits s) (j : Fin s) : Seed s where
  entry a b := y a*basis j b + basis j a*y b +
    (∑ i, y i*u i)*basis j a*basis j b
  symm a b := by ring

theorem action_surjective {u : Bits s} (hu : u ≠ 0) (y : Bits s) :
    ∃ T, action T u = y := by
  have h : ∃ j, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨j,hj⟩ := h
  have hj' : ∑ i, basis j i*u i = 1 := by simp [basis,ite_mul,bit_nonzero hj]
  refine ⟨preimage u y j,?_⟩
  funext a
  simp only [action,preimage,add_mul,sum_add_distrib]
  simp only [mul_assoc,← Finset.mul_sum,hj',mul_one]
  rw [add_assoc,mul_comm (basis j a),twice,add_zero]

def shear (S : Seed s) (x : Label s) : Label s := (x.1,x.2+action S x.1)

theorem shear_involution (S : Seed s) (x : Label s) : shear S (shear S x) = x := by
  have h : action S x.1 + action S x.1 = 0 := funext fun _ => twice _
  simp [shear,add_assoc,h]

theorem shear_symplectic (S : Seed s) (x y : Label s) :
    symp (shear S x) (shear S y) = symp x y := by
  have hh : (∑ i, x.1 i*action S y.1 i) = ∑ i, action S x.1 i*y.1 i := by
    simp only [action,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [S.symm i j]
    ring
  unfold symp shear
  simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib,hh]
  rw [add_add_add_comm,twice,add_zero]

def equalBit {X : Type*} (f : X → Bits s) (y : Bits s) (x : X) : ℝ :=
  if f x = y then 1 else 0

private theorem uniform {X : Type*} [Fintype X] [Nonempty X]
    (f : X → Bits s)
    (shifts : ∀ y, ∃ e : Equiv.Perm X, ∀ x, f (e x) = f x + y)
    (y : Bits s) :
    (∑ x, equalBit f y x)/Fintype.card X = 1/(2:ℝ)^s := by
  have he (t : Bits s) : (∑ x, equalBit f t x) = ∑ x, equalBit f 0 x := by
    obtain ⟨e,he⟩ := shifts t
    rw [← Equiv.sum_comp e (equalBit f t)]
    simp [equalBit,he]
  have h : (∑ _ : Bits s, ∑ x, equalBit f 0 x) = (Fintype.card X : ℝ) := by
    calc
      _ = ∑ t : Bits s, ∑ x, equalBit f t x :=
        sum_congr rfl (fun t _ => (he t).symm)
      _ = _ := by rw [sum_comm]; simp [equalBit]
  have hc : Fintype.card (Bits s) = 2^s := by simp [Bits,Bit,ZMod.card]
  rw [sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [he,div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
  exact h

/-- For a uniform symmetric S, every syndrome Su has the same mass. -/
theorem symmetric_uniform {u : Bits s} (hu : u ≠ 0) (y : Bits s) :
    (∑ S : Seed s, equalBit (fun T => action T u) y S)/Fintype.card (Seed s) =
      1/(2:ℝ)^s := by
  refine uniform _ ?_ y
  intro z
  obtain ⟨T,hT⟩ := action_surjective hu z
  exact ⟨translation T,fun S => (translation_action T S u).trans (by rw [hT])⟩

abbrev Rows (s k : ℕ) := Fin s → Label k

def dataSyndrome (x : Label k) (R : Rows s k) : Bits s := fun i => symp (R i) x

/-- The independent Pauli rows give a uniform vector of commutators
for any fixed nonzero data error. -/
theorem data_uniform {x : Label k} (hx : x ≠ 0) (y : Bits s) :
    (∑ R : Rows s k, equalBit (dataSyndrome x) y R)/Fintype.card (Rows s k) =
      1/(2:ℝ)^s := by
  refine uniform _ ?_ y
  intro z
  obtain ⟨q,hq⟩ := nondegenerate hx
  let Q : Rows s k := fun i => if z i = 0 then 0 else q
  refine ⟨Equiv.addRight Q,?_⟩
  intro R
  funext i
  change symp (R i + Q i) x = symp (R i) x + z i
  rw [symp_add]
  by_cases hz : z i = 0
  · simp [Q,hz,symp]
  · simp [Q,hq,bit_nonzero hz]

end Stream
end UniversalDistillation
