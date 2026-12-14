module

public import UniversalDistillation.CleanCode

/-!
# Packet boundaries and spill from incorrect group matches

Group words are transmitted contiguously and the packets are assigned
by the number of physical candidates, before the packet verdict. A
group with at most L candidates can contaminate at most two packets.
Unsuccessful group matching is charged through its actual footprint.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Pauli Packet

theorem consecutive {s L x : ℕ} (hL : 0 < L) (hx : x < L) :
    (s+x)/L = s/L ∨ (s+x)/L = s/L+1 := by
  have h₁ : s/L ≤ (s+x)/L := Nat.div_le_div_right (show s ≤ s+x by omega)
  have h₂ : (s+x)/L ≤ (s+L)/L := Nat.div_le_div_right (show s+x ≤ s+L by omega)
  rw [Nat.add_div_right _ hL] at h₂
  omega

/-- Physical packing. A group may contribute fewer candidates than
its input length, and a short closing group is permitted. -/
structure Batches (b k L d : ℕ) where
  n : ℕ
  μ : Fin n → ℝ
  positive : ∀ v, 0 ≤ μ v
  total : ∑ v, μ v = 1
  G : ℕ
  group : Fin G → Packet.Group (Fin n) k d
  count : ∑ g, (group g).b = b
  small : ∀ g, (group g).b*k ≤ L
  seed : ∀ g, (group g).fresh μ

variable {b k L d : ℕ} (T : Batches b k L d)

def Batches.raw (v : Fin T.n) := ∑ g, amount (T.group g) v

def Batches.start (v : Fin T.n) (g : Fin T.G) :=
  ∑ i ∈ univ with i < g, amount (T.group i) v

def Batches.faults (v : Fin T.n) :=
  ∑ g, if missed (T.group g) v then (1:ℝ) else 0

def Batches.spoiled (v : Fin T.n) (j : ℕ) :=
  ∃ g, missed (T.group g) v ∧
    ∃ x ∈ range (amount (T.group g) v), (T.start v g+x)/L = j

instance (v : Fin T.n) (j : ℕ) : Decidable (T.spoiled v j) := by
  unfold Batches.spoiled
  infer_instance

def Batches.cleanDelivery (q : ℕ) (v : Fin T.n) :=
  ∑ j ∈ range (T.raw v/L), if T.spoiled v j then 0 else L-2*q

theorem Batches.raw_le (v : Fin T.n) : T.raw v ≤ b*k := by
  have h := sum_le_sum (s := univ) (fun g _ =>
    Controller.raw_le (code (T.group g)) d ((T.group g).word v) ((T.group g).U v))
  rw [← sum_mul,T.count] at h
  exact h

private theorem indicator_le (S : Finset ℕ) (j : ℕ) :
    ∑ i ∈ S, (if j = i then (1:ℝ) else 0) ≤ 1 := by
  rw [sum_ite_eq]
  split <;> norm_num

/-- A complete packet can be marked only by a group touching it. -/
theorem Batches.spill (hL : 0 < L) (v : Fin T.n) (S : Finset ℕ) :
    (∑ j ∈ S, if T.spoiled v j then (1:ℝ) else 0) ≤ 2*T.faults v := by
  let f := fun g (j : ℕ) => if missed (T.group g) v then
    (if T.start v g/L = j then (1:ℝ) else 0) +
    (if T.start v g/L+1 = j then 1 else 0) else 0
  have he (j : ℕ) : (if T.spoiled v j then (1:ℝ) else 0) ≤ ∑ g, f g j := by
    have hp (g : Fin T.G) : 0 ≤ f g j := by unfold f; split_ifs <;> norm_num
    split
    next h =>
      obtain ⟨g,hg,x,hx,rfl⟩ := h
      apply le_trans _ (single_le_sum (f := fun i => f i ((T.start v g+x)/L))
        (fun i _ => hp i) (mem_univ g))
      have hsize : amount (T.group g) v ≤ L :=
        (Controller.raw_le (code (T.group g)) d ((T.group g).word v) ((T.group g).U v)).trans (T.small g)
      have hh := consecutive (s := T.start v g) hL ((mem_range.mp hx).trans_le hsize)
      unfold f
      rw [ite_eq_left hg]
      rcases hh with h | h <;> rw [h] <;> simp
    next => exact sum_nonneg fun g _ => hp g
  refine le_trans (sum_le_sum (fun j _ => he j)) ?_
  rw [sum_comm,Batches.faults,Finset.mul_sum]
  apply sum_le_sum
  intro g _
  by_cases hg : missed (T.group g) v
  · simp only [f,ite_eq_left hg,sum_add_distrib,mul_one]
    linarith only [indicator_le S (T.start v g/L),indicator_le S (T.start v g/L+1)]
  · simp [f,hg]

theorem Batches.mean_faults :
    (∑ v, T.μ v*T.faults v) ≤ T.G*(1/(2:ℝ)^d) := by
  have h := sum_le_sum (s := univ) (fun g _ =>
    miss_bound (T.group g) T.μ T.positive T.total (T.seed g))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simp only [Batches.faults,Finset.mul_sum]
  rw [sum_comm]
  exact h

end Controller
end UniversalDistillation
