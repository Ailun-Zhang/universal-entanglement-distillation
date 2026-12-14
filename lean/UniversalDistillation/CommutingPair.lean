module

public import UniversalDistillation.Rolling

/-!
# Two commuting controlled Paulis per datum

The two memory strings are sampled jointly. The proof uses symmetry
of their uniform ordered-pair law and the injective update of the
memory. Only the terminal comparison uses a full symplectic shuffle.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Rolling
open Finset Real Filter
open scoped Topology

open Pauli Hashing
variable {q : ℕ}

/-- One sample is an ordered pair of distinct, commuting, nonzero
Pauli labels on the memory. -/
structure Pair (q : ℕ) where
  p : Label q
  r : Label q
  p_ne : p ≠ 0
  r_ne : r ≠ 0
  distinct : p ≠ r
  commute : symp p r = 0

theorem Pair.ext {a b : Pair q} (hp : a.p = b.p) (hr : a.r = b.r) : a = b := by
  cases a
  cases b
  congr

instance : Fintype (Pair q) := Fintype.ofInjective
  (fun a : Pair q => (a.p,a.r)) (fun _ _ h => Pair.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def Ports.examplePair (J : Ports q) : Pair q where
  p := (fun i => if i = J.first then 1 else 0,0)
  r := (fun i => if i = J.second then 1 else 0,0)
  p_ne h := by
    have hh := congrArg (fun x : Label q => x.1 J.first) h
    simp at hh
  r_ne h := by
    have hh := congrArg (fun x : Label q => x.1 J.second) h
    simp at hh
  distinct h := by
    have hh := congrArg (fun x : Label q => x.1 J.first) h
    simp [J.distinct] at hh
  commute := by simp [symp]

theorem exists_pair (hq : 2 ≤ q) : Nonempty (Pair q) :=
  ⟨Ports.examplePair ⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp at this⟩⟩

def renamed (S : Shuffle q) (a : Pair q) : Pair q where
  p := S.perm a.p
  r := S.perm a.r
  p_ne := by
    intro h
    exact a.p_ne (S.perm.injective (h.trans (fixed_zero S).symm))
  r_ne := by
    intro h
    exact a.r_ne (S.perm.injective (h.trans (fixed_zero S).symm))
  distinct := S.perm.injective.ne a.distinct
  commute := (S.keeps _ _).trans a.commute

def permutePair (S : Shuffle q) : Equiv.Perm (Pair q) where
  toFun := renamed S
  invFun := renamed (inverse S)
  left_inv a := by apply Pair.ext <;> simp [renamed,inverse]
  right_inv a := by apply Pair.ext <;> simp [renamed,inverse]

def controlledAdd (u : Bit) (p : Label q) := if u = 0 then 0 else p

def injected (a : Pair q) (d : Data) := controlledAdd d.1 a.p + controlledAdd d.2 a.r

private theorem add_zero_iff (x y : Label q) : x+y = 0 ↔ y = x := by
  constructor
  · intro h
    rw [← add_zero y,← double_zero x,← add_assoc,add_comm y x,h,zero_add]
  · intro h
    rw [h,double_zero]

private theorem injected_ne (a : Pair q) {d : Data} (hd : d ≠ 0) : injected a d ≠ 0 := by
  unfold injected controlledAdd
  by_cases h1 : d.1 = 0 <;> by_cases h2 : d.2 = 0
  · exact (hd (Prod.ext h1 h2)).elim
  · simpa [h1,h2] using a.r_ne
  · simpa [h1,h2] using a.p_ne
  · simp [h1,h2,add_zero_iff,Ne.symm a.distinct]

private theorem injected_equivariant (S : Shuffle q) (a : Pair q) (d : Data) :
    injected (permutePair S a) d = S.perm (injected a d) := by
  unfold injected controlledAdd
  rw [linear]
  split_ifs <;> simp [permutePair,renamed,fixed_zero]

/-- Uniformity of P, Q and P+Q follows by reindexing the *pair* law.
It requires no independent random permutation on each physical step. -/
theorem injected_uniform [Nonempty (Pair q)] (hq : 2 ≤ q) {d : Data} (hd : d ≠ 0)
    (m : Label q) :
    (∑ a : Pair q, if injected a d = m then (1:ℝ) else 0) / Fintype.card (Pair q) =
      if m = 0 then 0 else price q := by
  let f := fun x : Label q => if x = m then (1:ℝ) else 0
  let b := if m = 0 then (0:ℝ) else price q
  have hS (S : Shuffle q) :
      (∑ a : Pair q, f (S.perm (injected a d))) = ∑ a : Pair q, f (injected a d) := by
    simp only [← injected_equivariant]
    exact Equiv.sum_comp (permutePair S) (fun a => f (injected a d))
  have hs : (0:ℝ) < Fintype.card (Shuffle q) := by positivity
  have ha : (0:ℝ) < Fintype.card (Pair q) := by positivity
  have hA (a : Pair q) : (∑ S : Shuffle q, f (S.perm (injected a d))) =
      b * Fintype.card (Shuffle q) :=
    (div_eq_iff hs.ne').mp (terminal_nonzero (by omega) (injected_ne a hd) m)
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun S _ => hS S)
  rw [sum_comm] at hh
  simp only [hA,sum_const,card_univ,nsmul_eq_mul] at hh
  change (∑ a, f (injected a d))/(Fintype.card (Pair q):ℝ) = b
  rw [div_eq_iff ha.ne']
  apply (mul_left_cancel₀ hs.ne')
  linarith only [hh]

/-- Two controlled Paulis with a Hadamard change of data basis between
them. The order matters because the first control updates the Z bit. -/
def advance (a : Pair q) (d : Data) (m : Label q) :=
  m + controlledAdd d.1 a.p + controlledAdd (d.2 + symp a.p m) a.r

theorem vanishing_iff (a : Pair q) (d : Data) (m : Label q) :
    advance a d m = 0 ↔ injected a d = m := by
  have hp : symp a.p (controlledAdd d.1 a.p) = 0 := by
    unfold controlledAdd
    split
    · simp [symp]
    · exact alternating _
  have hq (u : Bit) : symp a.p (controlledAdd u a.r) = 0 := by
    unfold controlledAdd
    split
    · simp [symp]
    · exact a.commute
  by_cases h : symp a.p m = 0
  · rw [advance,h,add_zero,add_assoc,add_zero_iff]
    rfl
  have he : advance a d m ≠ 0 := by
    intro hz
    apply h
    have hh : symp a.p (advance a d m) = symp a.p m := by
      rw [advance,symp_right,symp_right,hp,hq,add_zero,add_zero]
    rw [← hh,hz]
    simp [symp]
  have hi : injected a d ≠ m := by
    intro hh
    apply h
    rw [← hh,injected,symp_right,hp,hq,add_zero]
  exact iff_of_false he hi

end Rolling
end UniversalDistillation
