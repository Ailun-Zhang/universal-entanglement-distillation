module

public import UniversalDistillation.Commissioning

/-!
# An explicit universal index order for a finite-code compiler

A numerical codebook can be supplied directly. The finite-input
approximation property concerns a single protocol and one fixed source
at a time. Natural-number pairing gives one common order of descriptions,
including a separate recovery tolerance for each copy of a code.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Packet
open Finset Real Filter Online
open scoped Topology

open Delivery Memory
variable {S : Type*} {M : Delivery.Task S}

/-- Invalid descriptions may map to filler protocols. The cost can
include the maximum number of gates and local registers required for
one finite tile. No uniform approximation rate is required. -/
structure Compiler (M : Delivery.Task S) where
  decode : ∀ n k : ℕ, ℕ → M.Code n k
  cost : ℕ → ℕ → ℕ → ℕ
  approximate : ∀ n k (c : M.Code n k) (x : S) ε, M.err c x < ε →
    ∃ j, M.err (decode n k j) x < ε

variable (C : Compiler M)

def index (l k q j : ℕ) := Nat.pair l (Nat.pair k (Nat.pair q j))

def unindex (i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let l := i.unpair.1
  let k := i.unpair.2.unpair.1
  let q := i.unpair.2.unpair.2.unpair.1
  let j := i.unpair.2.unpair.2.unpair.2
  (l,k,q,j)

def Compiler.assemble (k : ℕ × ℕ × ℕ × ℕ) : Expert M :=
  ⟨k.1+1,k.2.1+1,k.2.2.1,C.decode (k.1+1) (k.2.1+1) k.2.2.2,Nat.succ_pos _,Nat.succ_pos _⟩

def Compiler.entry (i : ℕ) := C.assemble (unindex i)

def Compiler.library : Library M where
  menu := C.entry
  footprint i := C.cost (i.unpair.1+1) (i.unpair.2.unpair.1+1) i.unpair.2.unpair.2.unpair.2

theorem Compiler.enumerated (l k q j : ℕ) :
    C.library.menu (index l k q j) =
      ⟨l+1,k+1,q,C.decode (l+1) (k+1) j,Nat.succ_pos _,Nat.succ_pos _⟩ ∧
    C.library.footprint (index l k q j) = C.cost (l+1) (k+1) j := by
  have he : unindex (index l k q j) = (l,k,q,j) := by simp [unindex,index]
  constructor
  · change C.entry (index l k q j) = _
    exact congrArg C.assemble he
  · simp [Compiler.library,index]

theorem Compiler.covers : Covers C.library.menu := by
  intro x n k q hn hk c ε hc
  obtain ⟨j,hj⟩ := C.approximate n k c x ε hc
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨index l k q j,?_⟩
  rw [(C.enumerated l k q j).1]
  exact ⟨rfl,rfl,rfl,hj⟩

/-- This version has a specified, common portfolio on both sides of
the theorem. The implementation premise only concerns that portfolio.
The probability lower limit is compared with the full task. -/
theorem Compiler.streaming {β : ℝ} (hβ : 0 < β)
    (run : ∀ x, Implementation C.library β x) :
    (∀ x, (∀ N, 0 < N → ((run x).finalCheck N).risk ≤ budget β N) ∧
      (run x).rate = M.capacity x) ∧
      Tendsto (fun N => (workspace β N:ℝ)/logs N) atTop (𝓝 ((1+β)/2)) :=
  ⟨fun x => ⟨fun N hN => ((run x).finalCheck N).safe hN,
    (run x).optimal hβ C.covers⟩,workspace_limit hβ⟩

/-- Any finite sequence of verified short experiments may be used
before the explicit packet controller. -/
theorem Compiler.with_initial {β : ℝ} (hβ : 0 < β)
    (run : ∀ x, Implementation C.library β x) (cut : ℕ)
    (init : ∀ _ : S, ∀ N, N ≤ cut → Initial β N) :
    ∀ x, (∀ N, 0 < N → splicedRisk (run x) cut (init x) N ≤ budget β N) ∧
      splicedRate (run x) cut (init x) = M.capacity x :=
  fun x => finite_prefix (run x) cut (init x) hβ C.covers

end Packet
end UniversalDistillation
