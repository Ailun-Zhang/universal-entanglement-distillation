module

public import UniversalDistillation.Prefix

/-!
# Binary symplectic shuffles

A shuffle is a permutation preserving the Pauli commutator form. Two
transvections suffice to send any nonzero label to any other. This gives
the uniform distribution on nonzero differences used for fresh hashing.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace UniversalDistillation
namespace Hashing
open Finset Pauli

variable {K : ℕ}

private lemma bit_double (a : Bit) : a+a = 0 := by fin_cases a <;> decide

lemma double_zero (x : Label K) : x+x = 0 := by
  ext i <;> simp [bit_double]

lemma symmetric (x y : Label K) : symp x y = symp y x := by
  unfold symp
  apply sum_congr rfl
  intro i _
  ac_rfl

lemma alternating (x : Label K) : symp x x = 0 := by
  apply sum_eq_zero
  intro i _
  rw [mul_comm (x.2 i) (x.1 i)]
  exact bit_double _

lemma symp_right (x y z : Label K) : symp x (y+z) = symp x y + symp x z := by
  rw [symmetric,symp_add,symmetric y,symmetric z]

structure Shuffle (K : ℕ) where
  perm : Equiv.Perm (Label K)
  keeps : ∀ x y, symp (perm x) (perm y) = symp x y

lemma shuffle_ext {S T : Shuffle K} (h : ∀ x, S.perm x = T.perm x) : S = T := by
  have e := Equiv.ext h
  cases S
  cases T
  congr

instance : Fintype (Shuffle K) := Fintype.ofInjective
  (fun S : Shuffle K => fun x => S.perm x) (fun _ _ h => shuffle_ext (congrFun h))

instance : Nonempty (Shuffle K) := ⟨⟨Equiv.refl _,fun _ _ => rfl⟩⟩

theorem fixed_zero (S : Shuffle K) : S.perm 0 = 0 := by
  by_contra h
  obtain ⟨b,hb⟩ := nondegenerate h
  obtain ⟨x,rfl⟩ := S.perm.surjective b
  rw [S.keeps] at hb
  simp [symp] at hb

/-- This follows from preservation of the form and nondegeneracy. -/
theorem linear (S : Shuffle K) (x y : Label K) :
    S.perm (x+y) = S.perm x + S.perm y := by
  have hzero : S.perm (x+y) + (S.perm x + S.perm y) = 0 := by
    by_contra h
    obtain ⟨b,hb⟩ := nondegenerate h
    obtain ⟨z,rfl⟩ := S.perm.surjective b
    rw [symp_right,symp_right,S.keeps,S.keeps,S.keeps,symp_right,bit_double] at hb
    exact zero_ne_one hb
  rw [← add_zero (S.perm (x+y)),← double_zero (S.perm x+S.perm y),← add_assoc,
    hzero,zero_add]

def transvection (v x : Label K) := if symp x v = 0 then x else x+v

lemma involution (v : Label K) : Function.Involutive (transvection v) := by
  intro x
  by_cases h : symp x v = 0
  · simp [transvection,h]
  · simp [transvection,h,symp_add,alternating,add_assoc,double_zero]

def shear (v : Label K) : Shuffle K where
  perm := ⟨transvection v,transvection v,involution v,involution v⟩
  keeps x y := by
    change symp (transvection v x) (transvection v y) = symp x y
    by_cases hx : symp x v = 0 <;> by_cases hy : symp y v = 0
    · simp [transvection,hx,hy]
    · simp [transvection,hx,hy,symp_right]
    · simp [transvection,hx,hy,symp_add,symmetric v y]
    · simp [transvection,symp_add,symp_right,symmetric v y,
        alternating,bit_nonzero hx,bit_nonzero hy,add_assoc,bit_double]

private lemma shear_maps (x y : Label K) (h : symp x y = 1) :
    (shear (x+y)).perm x = y := by
  change transvection (x+y) x = y
  simp [transvection,symp_right,alternating,h,← add_assoc,double_zero]

private lemma bridge {x y : Label K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ b, symp x b = 1 ∧ symp b y = 1 := by
  obtain ⟨b,hb⟩ := nondegenerate hx
  obtain ⟨c,hc⟩ := nondegenerate hy
  by_cases h₁ : symp b y = 0
  · by_cases h₂ : symp c x = 0
    · exact ⟨b+c,by rw [symmetric,symp_add,hb,h₂,add_zero],by rw [symp_add,h₁,hc,zero_add]⟩
    · exact ⟨c,by rw [symmetric,bit_nonzero h₂],hc⟩
  · exact ⟨b,by rw [symmetric,hb],bit_nonzero h₁⟩

def compose (S T : Shuffle K) : Shuffle K :=
  ⟨S.perm.trans T.perm,fun x y => by simp only [Equiv.trans_apply,T.keeps,S.keeps]⟩

def inverse (S : Shuffle K) : Shuffle K :=
  ⟨S.perm.symm,fun x y => by
    rw [← S.keeps (S.perm.symm x) (S.perm.symm y)]
    simp⟩

theorem transitive {x y : Label K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ S : Shuffle K, S.perm x = y := by
  obtain ⟨b,hb,hb'⟩ := bridge hx hy
  refine ⟨compose (shear (x+b)) (shear (b+y)), ?_⟩
  simp only [compose,Equiv.trans_apply,shear_maps x b hb,shear_maps b y hb']

def reindex (S : Shuffle K) : Equiv.Perm (Shuffle K) where
  toFun := compose S
  invFun := compose (inverse S)
  left_inv T := by
    apply shuffle_ext
    intro x
    simp [compose,inverse]
  right_inv T := by
    apply shuffle_ext
    intro x
    simp [compose,inverse]

theorem same_mass {x y : Label K} (hx : x ≠ 0) (hy : y ≠ 0)
    (f : Label K → ℝ) :
    (∑ S : Shuffle K, f (S.perm y)) = ∑ S : Shuffle K, f (S.perm x) := by
  obtain ⟨T,hT⟩ := transitive hx hy
  have h := Equiv.sum_comp (reindex T) (fun S => f (S.perm x))
  simpa [reindex,compose,hT] using h

end Hashing
end UniversalDistillation
