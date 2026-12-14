module

public import UniversalDistillation.NetRate
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Data.EReal.Basic

/-!
# A common menu of finite protocols and the operational benchmark

A code is any admissible fixed-length operation. For a source it can be a
two-way local protocol, and for a channel it can be an adaptive strategy.
The countable reduction uses continuity of each fixed experiment on a
second-countable parameter space. It does not require uniform continuity
over codes or a metric entropy estimate.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter
open scoped Topology

open TopologicalSpace Budget
variable {S : Type*}

structure Task (S : Type*) where
  Code : ℕ → ℕ → Type*
  filler : ∀ n k, Code n k
  err : ∀ {n k}, Code n k → S → ℝ
  bounds : ∀ {n k} (c : Code n k) s, 0 ≤ err c s ∧ err c s ≤ 1
  empty : ∀ n s, err (filler n 0) s = 0

variable (M : Task S)

/-- Fixed-length error can be made arbitrarily small at all sufficiently
large lengths. The code may depend on the source s. -/
def Task.fixed (s : S) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ c : M.Code N ⌊(N:ℝ)*R⌋₊, M.err c s < ε

/-- Extended reals allow unbounded attainable rates. -/
def Task.capacity (s : S) : EReal := ⨆ R : ℝ, ⨆ _ : M.fixed s R, (R:EReal)

theorem Task.fixed_zero (s : S) : M.fixed s 0 := by
  refine ⟨le_rfl,fun ε he => Eventually.of_forall ?_⟩
  intro N
  refine ⟨M.filler _ _,?_⟩
  rw [mul_zero,Nat.floor_zero,M.empty]
  exact he

theorem Task.below_capacity {s : S} {R : ℝ} (h : (R:EReal) < M.capacity s) :
    ∃ r, M.fixed s r ∧ R < r := by
  obtain ⟨r,hr⟩ := lt_iSup_iff.mp h
  obtain ⟨hf,hgt⟩ := lt_iSup_iff.mp hr
  exact ⟨r,hf,EReal.coe_lt_coe_iff.mp hgt⟩

def fraction (q : ℕ) : ℝ := 1/((q:ℝ)+2)

theorem fraction_range (q : ℕ) : 0 < fraction q ∧ fraction q ≤ 1/2 := by
  unfold fraction
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

/-- An expert repeats the code on disjoint tiles. The index q selects
the allowable fraction 1/(q+2) of bad tiles before error correction. -/
structure Expert where
  width : ℕ
  pairs : ℕ
  q : ℕ
  code : M.Code width pairs
  hw : 0 < width
  hk : 0 < pairs

variable {M}

def Expert.error (E : Expert M) (s : S) := M.err E.code s
def Expert.gross (E : Expert M) := (E.pairs:ℝ)/E.width
def Expert.net (E : Expert M) :=
  ((E.pairs:ℝ) - perTile E.pairs (fraction E.q))/E.width

def Covers (menu : ℕ → Expert M) : Prop :=
  ∀ (s : S) (l k q : ℕ), 0 < l → 0 < k → ∀ (c : M.Code l k)
    (ε : ℝ), M.err c s < ε →
    ∃ j, (menu j).width = l ∧ (menu j).pairs = k ∧ (menu j).q = q ∧
      (menu j).error s < ε

/-- Use rational error sublevels, separately for each pair of input and
output sizes. The union of the selected subcovers is countable. -/
theorem common_menu (M : Task S) [TopologicalSpace S] [SecondCountableTopology S]
    (hc : ∀ n k (c : M.Code n k), Continuous (M.err c)) :
    ∃ menu : ℕ → Expert M, Covers menu := by
  classical
  let U := fun n k (r : ℚ) (c : M.Code n k) => {s | M.err c s < (r:ℝ)}
  have hsub (n k : ℕ) (r : ℚ) :
      ∃ g : ℕ → M.Code n k, (⋃ i, U n k r (g i)) = ⋃ c, U n k r c := by
    let _ : Nonempty (M.Code n k) := ⟨M.filler n k⟩
    exact eq_open_union_nat (U n k r) (fun c => isOpen_lt (hc n k c) continuous_const)
  choose chooseCode hcover using hsub
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × ℚ × ℕ)
  let build : ℕ × ℕ × ℕ × ℚ × ℕ → Expert M := fun (l,k,q,r,i) =>
    ⟨l+1,k+1,q,chooseCode (l+1) (k+1) r i,Nat.succ_pos _,Nat.succ_pos _⟩
  refine ⟨fun j => build (f j),?_⟩
  intro s l k q hl hk c ε he
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn he
  have hs : s ∈ ⋃ i, U l k r (chooseCode l k r i) := by
    rw [hcover]
    exact Set.mem_iUnion.mpr ⟨c,hr⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨j,hj⟩ := hf (l,k,q,r,i)
  refine ⟨j,?_⟩
  simp only [hj]
  exact ⟨rfl,rfl,rfl,lt_trans hi hr'⟩

/-- Choose a *single* tile before sending the total input length to
infinity. Its allowed error is chosen after the hashing tolerance. -/
theorem fixed_expert {menu : ℕ → Expert M} (hm : Covers menu) {s : S} {r R : ℝ}
    (fixed : M.fixed s r) (hR : 0 ≤ R) (hr : R < r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, R < (menu j).net ∧
      (menu j).gross * ((menu j).error s / fraction (menu j).q) < δ := by
  have hr' := hR.trans_lt hr
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt (show 0 < (r-R)/(4*r) by
    exact div_pos (by linarith) (by positivity))
  have ha : fraction q < (r-R)/(4*r) := by
    exact (one_div_le_one_div_of_le (by positivity) (by linarith :
      (q:ℝ)+1 ≤ (q:ℝ)+2)).trans_lt hq
  have ha' := (fraction_range q).1
  have hd : 0 < r-R-2*r*fraction q := by
    rw [lt_div_iff₀ (by positivity)] at ha
    linarith only [ha,hr]
  let ε := δ*fraction q/r
  have he : 0 < ε := by unfold ε; positivity
  have hl : ∀ᶠ l : ℕ in atTop, (1:ℝ) < l*r ∧
      1 + binaryEntropy (fraction q) < l*(r-R-2*r*fraction q) :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hr').eventually
      (eventually_gt_atTop 1)).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually
      (eventually_gt_atTop _))
  obtain ⟨l,⟨h1,h2⟩,h3,c,hc⟩ :=
    (hl.and ((eventually_gt_atTop 0).and (fixed.2 ε he))).exists
  let k := ⌊(l:ℝ)*r⌋₊
  have hk : 0 < k := Nat.le_floor (by simpa using h1.le)
  have hl' : 0 < (l:ℝ) := by exact_mod_cast h3
  obtain ⟨j,hjl,hjk,hjq,hje⟩ := hm s l k q h3 hk c ε hc
  have hk' : (k:ℝ) ≤ l*r := Nat.floor_le (by positivity)
  refine ⟨j,?_,?_⟩
  · rw [Expert.net,hjl,hjk,hjq,lt_div_iff₀ hl',perTile]
    have hh : (l:ℝ)*r < k+1 := Nat.lt_floor_add_one _
    linarith only [h2,hh,mul_le_mul_of_nonneg_right hk' ha'.le]
  · rw [Expert.gross,hjl,hjk,hjq]
    have hkg : (k:ℝ)/l ≤ r := (div_le_iff₀ hl').mpr (by linarith only [hk'])
    have hne : 0 ≤ (menu j).error s := (M.bounds _ _).1
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hkg (div_nonneg hne ha'.le)) ?_
    unfold ε at hje
    field_simp at hje ⊢
    linarith only [hje]

end Delivery
end UniversalDistillation
