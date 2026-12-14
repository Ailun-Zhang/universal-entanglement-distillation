module

public import UniversalDistillation.StreamingRate

/-!
# Cold starts, concrete group sizes and active registers

The asymptotic controller may be preceded by any finite family of
safe experiments. The bound on each finite-length risk is preserved.
The workspace statement counts a running code, two bounded group
buffers, the coherent verifier register and one arriving qubit.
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

/-- The grouping in the protocol. A shorter nonempty last group is allowed. -/
def groupSize (N k : ℕ) := ⌊√(level N:ℝ)/k⌋₊

theorem full_group {N k : ℕ} (hk : 0 < k) (hK : k ≤ slots N) (hw : 2 ≤ w N) :
    0 < groupSize N k ∧ w N/2 ≤ groupSize N k ∧
      (groupSize N k:ℝ)*k ≤ √(level N:ℝ) := by
  have he : w N^2 = √(level N:ℝ) := Real.sq_sqrt (by positivity)
  have hkp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hku := (Nat.cast_le.mpr hK).trans (slot_le (show 1 ≤ w N by linarith))
  have hdiv : w N ≤ √(level N:ℝ)/k := by
    rw [le_div_iff₀ hkp,← he,sq]
    exact mul_le_mul_of_nonneg_left hku (by linarith)
  have hfloor : √(level N:ℝ)/k < (groupSize N k:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨Nat.floor_pos.mpr (by linarith), by linarith,
    (le_div_iff₀ hkp).mp (Nat.floor_le (by positivity))⟩

/-- Charging the conservative register never weakens the lower bound
on the release from correctly matched packets. -/
theorem release_budget (β : ℝ) (N packets : ℕ) :
    packets*(size N-2*needed β N) ≤ packets*(size N-2*register β N) :=
  Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (register_le β N)) _)

structure Occupancy (β : ℝ) (N : ℕ) where
  code : ℕ
  first : ℕ
  second : ℕ
  buffer : ℕ
  arrival : ℕ
  admitted : code ≤ slots N
  small₁ : (first:ℝ) ≤ √(level N:ℝ)
  small₂ : (second:ℝ) ≤ √(level N:ℝ)
  reserved : buffer ≤ register β N
  one : arrival ≤ 1

def Occupancy.total {β : ℝ} {N : ℕ} (Q : Occupancy β N) :=
  Q.code + Q.first + Q.second + Q.buffer + Q.arrival

theorem Occupancy.bound {β : ℝ} {N : ℕ} (Q : Occupancy β N) :
    Q.total ≤ workspace β N := by
  have h1 := Nat.cast_le (α := ℝ) |>.mp (Q.small₁.trans (Nat.le_ceil _))
  have h2 := Nat.cast_le (α := ℝ) |>.mp (Q.small₂.trans (Nat.le_ceil _))
  have h3 := Q.reserved.trans (register_le β N)
  have h4 := Q.admitted
  have h5 := Q.one
  unfold Occupancy.total workspace
  omega

/-- An independent choice of finite protocol at a short length. The
safety certificate uses the same risk convention as the long protocol. -/
structure Initial (β : ℝ) (N : ℕ) where
  n : ℕ
  mass : Fin n → ℝ
  delivered : Fin n → ℕ
  failure : Fin n → ℝ
  nonnegative : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1
  bounded : ∀ i, 0 ≤ failure i ∧ failure i ≤ mass i
  safe : 0 < N → ∑ i, failure i ≤ budget β N

variable {S : Type*} {M : Delivery.Task S} {P : Library M} {x : S} {β : ℝ}
  (L : Implementation P β x) (cut : ℕ) (init : ∀ N, N ≤ cut → Initial β N)

def splicedRisk (N : ℕ) :=
  if h : N ≤ cut then ∑ i, (init N h).failure i else (L.finalCheck N).risk

def splicedShort (R : ℝ) (N : ℕ) :=
  if h : N ≤ cut then
    ∑ i, if ((init N h).delivered i:ℝ) < N*R then (init N h).mass i else 0
  else (L.tree N).execute.short N R

def splicedRate : EReal := ⨆ R : ℝ,
  ⨆ _ : 0 ≤ R ∧ Tendsto (splicedShort L cut init R) atTop (𝓝 0), (R:EReal)

/-- The cutoff is arbitrary. In particular one may choose 1024, use a
dedicated protocol there, and abort at earlier unsupported lengths. -/
theorem finite_prefix (hβ : 0 < β) (hc : Covers P.menu) :
    (∀ N, 0 < N → splicedRisk L cut init N ≤ budget β N) ∧
      splicedRate L cut init = M.capacity x := by
  constructor
  · intro N hn
    unfold splicedRisk
    split
    next h => exact (init N h).safe hn
    next => exact (L.finalCheck N).safe hn
  · refine Eq.trans ?_ (L.optimal hβ hc)
    unfold splicedRate Implementation.rate
    apply iSup_congr
    intro R
    have he : splicedShort L cut init R =ᶠ[atTop]
        packetShort P (fun N => (L.tree N).execute) R := by
      filter_upwards [eventually_gt_atTop cut] with N hn
      rw [splicedShort,dite_eq_right (not_le_of_gt hn)]
      rfl
    rw [tendsto_congr' he]
    rfl

end Packet
end UniversalDistillation
