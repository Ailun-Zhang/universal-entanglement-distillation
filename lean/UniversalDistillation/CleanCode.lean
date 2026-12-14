module

public import UniversalDistillation.SlowPackets

/-!
# A one-bit clean word in each verification group

Reserve a one-bit code for the clean word. Nonzero words receive a
one-bit prefix followed by the previous tile description. A false
match at an earlier depth can spoil output quality, but never reduces
the number of physical candidates passed on to packet verification.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Packet Pauli Hashing Delivery

variable {M : ℕ}

def cleanCost (c : Label M → ℕ) (ideal : Label M) (x : Label M) :=
  if x = ideal then 1 else c x + 1

theorem clean_kraft (c : Label M → ℕ) (ideal : Label M)
    (hk : (∑ x, (1:ℝ)/2^(c x)) ≤ 1) :
    (∑ x, (1:ℝ)/2^(cleanCost c ideal x)) ≤ 1 := by
  have hp (x : Label M) : (1:ℝ)/2^(cleanCost c ideal x) ≤
      (if x = ideal then (1:ℝ)/2 else 0) + ((1:ℝ)/2^(c x))/2 := by
    rw [cleanCost]
    split
    · rw [pow_one]
      exact le_add_of_nonneg_right (by positivity)
    next =>
      rw [pow_succ,zero_add,div_mul_eq_div_div]
  have h := sum_le_sum (s := univ) (fun x _ => hp x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte] at h
  have ht : (∑ x, ((1:ℝ)/2^(c x))/2) = (∑ x, (1:ℝ)/2^(c x))/2 := by
    simp only [div_eq_mul_inv,← sum_mul]
  linarith only [h,ht,hk]

/-- The maximum remaining length among all matching prefixes is
the result of stopping at the earliest match. -/
def raw (c : Label M → ℕ) (h : ℕ) (x : Label M) (U : Shuffle M) :=
  Finset.univ.sup (fun y : Label M =>
    if nullSyndrome (c y+h) (U.perm x + U.perm y) then M-(c y+h) else 0)

theorem raw_lower (c : Label M → ℕ) (h : ℕ) (x : Label M) (U : Shuffle M) :
    M ≤ raw c h x U + (c x+h) := by
  have hh : nullSyndrome (c x+h) (U.perm x+U.perm x) := by
    rw [double_zero]
    simp [nullSyndrome]
  have hs := Finset.le_sup (s := univ)
    (f := fun y : Label M => if nullSyndrome (c y+h) (U.perm x+U.perm y)
      then M-(c y+h) else 0) (mem_univ x)
  rw [ite_eq_left hh] at hs
  change M-(c x+h) ≤ raw c h x U at hs
  omega

theorem raw_le (c : Label M → ℕ) (h : ℕ) (x : Label M) (U : Shuffle M) :
    raw c h x U ≤ M := by
  apply Finset.sup_le
  intro y _
  split
  · exact Nat.sub_le _ _
  next => exact Nat.zero_le _

theorem raw_exact {c : Label M → ℕ} {h : ℕ} {x : Label M} {U : Shuffle M}
    (hf : ¬falsePrefix c h x U) : raw c h x U = M-(c x+h) := by
  refine le_antisymm ?_ (by have := raw_lower c h x U; omega)
  apply Finset.sup_le
  intro y _
  split
  next hs =>
    by_cases hy : y = x
    · rw [hy]
    · have he : M ≤ c y+h := le_of_not_gt (fun hh => hf ⟨y,hy,hh,hs⟩)
      rw [Nat.sub_eq_zero_of_le he]
      exact Nat.zero_le _
  next => exact Nat.zero_le _

/-- A clean word of sixteen pairs at depth 1+6 leaves exactly nine. -/
theorem sixteen {x : Label 16} (c : Label 16 → ℕ) (U : Shuffle 16) :
    raw (cleanCost c x) 6 x U = 9 := by
  have hl := raw_lower (cleanCost c x) 6 x U
  simp [cleanCost] at hl
  refine le_antisymm ?_ (by omega)
  apply Finset.sup_le
  intro y _
  unfold cleanCost
  split_ifs <;> omega

variable {Ω : Type*} [Fintype Ω] {k h : ℕ} (G : Packet.Group Ω k h)

def code (y : Label (G.b*k)) := cleanCost G.cost (pack G.b k 0) y
def amount (v : Ω) := raw (code G) h (G.word v) (G.U v)
def missed (v : Ω) : Prop := falsePrefix (code G) h (G.word v) (G.U v)
instance (v : Ω) : Decidable (missed G v) := by unfold missed; infer_instance

omit [Fintype Ω] in
theorem output_lower (v : Ω) :
    G.b*(k:ℝ) ≤ amount G v + (1 + G.b + 2*k*(∑ i, G.bad v i) + h) := by
  have hc : code G (G.word v) ≤ 1+G.cost (G.word v) := by
    unfold code cleanCost
    split <;> omega
  have hu := Nat.cast_le (α := ℝ) |>.mpr (raw_lower (code G) h (G.word v) (G.U v))
  have he := Nat.cast_le (α := ℝ) |>.mpr hc
  unfold amount
  push_cast at he hu
  linarith only [he,hu,G.length_eq v]

theorem miss_bound (μ : Ω → ℝ) (hp : ∀ v, 0 ≤ μ v) (hn : ∑ v, μ v = 1)
    (hu : G.fresh μ) :
    (∑ v, μ v*(if missed G v then (1:ℝ) else 0)) ≤ 1/2^h := by
  have hc : (∑ y, (1:ℝ)/2^(G.cost y)) ≤ 1 := by
    rw [← Equiv.sum_comp (pack G.b k) (fun y => (1:ℝ)/2^(G.cost y))]
    simpa only [Packet.Group.cost,Equiv.symm_apply_apply] using
      (show (∑ x, (1:ℝ)/2^(Prefix.length (fun _ : Fin G.b => k) x)) ≤ 1 from
        Prefix.kraft (fun _ : Fin G.b => k))
  have hk := clean_kraft G.cost (pack G.b k 0) hc
  have he := hu (fun x U => if falsePrefix (code G) h x U then 1 else 0)
  have hsum : (∑ v, μ v*(1/(2:ℝ)^h)) = 1/2^h := by rw [← sum_mul,hn,one_mul]
  refine he.trans_le (le_trans (sum_le_sum ?_) hsum.le)
  exact fun v _ => mul_le_mul_of_nonneg_left
    (prefix_risk (code G) h (G.word v) hk) (hp v)

end Controller
end UniversalDistillation
