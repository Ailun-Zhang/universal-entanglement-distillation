module

public import UniversalDistillation.Symplectic

/-!
# Fresh symplectic hashing

After a uniformly chosen binary symplectic permutation the first s X
coordinates are measured. For any two distinct Pauli labels we compute the
exact probability that all s coordinates agree, including the convention
s = 0. These coordinates are nested for a shared permutation at all s.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace UniversalDistillation
namespace Hashing
open Finset Pauli

variable {K : ℕ}

/-- Double counting. Every nonzero vector has the same orbit mass. -/
theorem uniform_difference {x : Label K} (hx : x ≠ 0) (f : Label K → ℝ) :
    ((2:ℝ)^(2*K)-1) * (∑ S : Shuffle K, f (S.perm x)) =
      Fintype.card (Shuffle K) * ((∑ y : Label K, f y) - f 0) := by
  have h : (∑ y ∈ univ.erase (0 : Label K), ∑ S : Shuffle K, f (S.perm y)) =
      ∑ _y ∈ univ.erase (0 : Label K), ∑ S : Shuffle K, f (S.perm x) :=
    sum_congr rfl (fun _ hy => same_mass hx (mem_erase.mp hy).1 f)
  rw [sum_comm] at h
  have hd (S : Shuffle K) : (∑ y ∈ univ.erase (0 : Label K), f (S.perm y)) =
      (∑ y : Label K, f y) - f 0 := by
    rw [sum_erase_eq_sub (mem_univ _), fixed_zero, Equiv.sum_comp S.perm f]
  simp only [hd,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Prefix.alphabet_size,nsmul_eq_mul] at h
  rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at h
  exact h.symm

private def pad (s r : ℕ) :
    ((Fin r → Bit) × (Fin (s+r) → Bit)) ↪ Label (s+r) where
  toFun z := (Fin.append (0 : Fin s → Bit) z.1, z.2)
  inj' := by
    intro x y h
    apply Prod.ext
    · funext i
      have hh := congrArg (fun v : Label (s+r) => v.1 (Fin.natAdd s i)) h
      simpa only [Fin.append_right] using hh
    · exact congrArg (fun z : Label (s+r) => z.2) h

def nullSyndrome (s : ℕ) (x : Label K) : Prop := ∀ i, (i : Fin K).val < s → x.1 i = 0

instance (s : ℕ) (x : Label K) : Decidable (nullSyndrome s x) := by
  unfold nullSyndrome
  infer_instance

private lemma kernel_eq (s r : ℕ) :
    Finset.univ.filter (fun x : Label (s+r) => nullSyndrome s x) = univ.map (pad s r) := by
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_map]
  constructor
  · intro h
    refine ⟨(fun i => x.1 (Fin.natAdd s i),x.2),?_⟩
    apply Prod.ext
    · funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        exact (Fin.append_left (0 : Fin s → Bit)
          (fun i : Fin r => x.1 (Fin.natAdd s i)) j).trans (h (Fin.castAdd r j) j.isLt).symm
      · intro j
        exact Fin.append_right (0 : Fin s → Bit) (fun i : Fin r => x.1 (Fin.natAdd s i)) j
    · rfl
  · rintro ⟨z,rfl⟩
    intro i hi
    let j : Fin s := ⟨i.val,hi⟩
    have hj : Fin.castAdd r j = i := Fin.ext rfl
    rw [← hj]
    exact Fin.append_left (0 : Fin s → Bit) z.1 j

theorem kernel_size {s : ℕ} (hs : s ≤ K) :
    #{x : Label K | nullSyndrome s x} = 2^(2*K-s) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [kernel_eq,card_map,card_univ]
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card]
  rw [← pow_add]
  congr 1
  omega

def hit (s : ℕ) (x : Label K) : ℝ := if nullSyndrome s x then 1 else 0

theorem escape_exact {s : ℕ} (hK : 0 < K) (hs : s ≤ K)
    {x : Label K} (hx : x ≠ 0) :
    (∑ S : Shuffle K, hit s (S.perm x)) / Fintype.card (Shuffle K) = escape K s := by
  have h := uniform_difference hx (hit s)
  have hz : hit s (0 : Label K) = 1 := by simp [hit,nullSyndrome]
  have hsum : ∑ y : Label K, hit s y = (2:ℝ)^(2*K-s) := by
    simp only [hit,sum_boole,kernel_size hs,Nat.cast_pow,Nat.cast_ofNat]
  rw [hsum,hz] at h
  have hp : (0:ℝ) < 2^(2*K)-1 := sub_pos.mpr
    (one_lt_pow₀ (by norm_num) (by omega))
  rw [escape,div_eq_div_iff (by positivity) hp.ne']
  linarith only [h]

/-- The collision indicator compares the first s syndrome coordinates. -/
def collision (s : ℕ) (x y : Label K) (S : Shuffle K) : ℝ :=
  hit s (S.perm x + S.perm y)

theorem collision_exact {s : ℕ} (hK : 0 < K) (hs : s ≤ K)
    {x y : Label K} (hne : x ≠ y) :
    (∑ S : Shuffle K, collision s x y S) / Fintype.card (Shuffle K) = escape K s := by
  have h : x + y ≠ 0 := by
    intro he
    apply hne
    rw [← add_zero x,← double_zero y,← add_assoc,he,zero_add]
  simp only [collision,← linear]
  exact escape_exact hK hs h

end Hashing
end UniversalDistillation
