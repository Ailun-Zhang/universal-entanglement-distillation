module

public import UniversalDistillation.PacketMemory

/-!
# The packet protocol at arbitrary polynomial risk

This is a second operational realization of the rate theorem.
The learner sees actual deliveries. Its feedback tree, the stationary
single-tile law, the fresh rolling checks, and admissible truncation are
finite-length inputs. Neither a comparator rate nor an ergodic limit
is part of the interface.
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

variable {S : Type*} {M : Delivery.Task S} {β : ℝ} {N : ℕ} {D : Design}

/-- Unused packet positions can have zero weight. The risk comparison
is per packet, conditioned before sampling its rolling checks. -/
structure Release (β : ℝ) (N : ℕ) (T : Run D) where
  count : ℕ
  bound : count*size N ≤ N*slots N
  flag : Fin count → Fin T.n → Bool
  verification : Fin count → Portion (register β N)
  charged : ∀ i, (∑ w, if flag i w then T.μ w else 0) ≤ (verification i).risk

variable {T : Run D} (V : Release β N T)

def Release.bad (w : Fin T.n) := decide (∃ i, V.flag i w = true)
def Release.risk := ∑ w, if V.bad w then T.μ w else 0

/-- Uniform over all laws of the words entering the verifier. -/
theorem Release.safe (hN : 0 < N) : V.risk ≤ budget β N := by
  have hh (i : Fin V.count) :
      (∑ w, if V.flag i w then T.μ w else 0) ≤ Rolling.price (register β N) :=
    (V.charged i).trans ((V.verification i).safe (le_max_left _ _))
  have hs := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_comm] at hs
  refine le_trans ?_ (hs.trans (capacity_of_register β hN V.bound))
  unfold Release.risk
  apply sum_le_sum
  intro w _
  have hp (i : Fin V.count) (_ : i ∈ univ) : 0 ≤ if V.flag i w then T.μ w else 0 := by
    split
    · exact T.nonneg w
    · exact le_rfl
  split
  next h =>
    obtain ⟨i,hi⟩ := of_decide_eq_true h
    simpa [hi] using (single_le_sum hp (mem_univ i))
  next => exact sum_nonneg hp

def Cut (M : Delivery.Task S) (x : S) : Prop :=
  ∀ k, ∃ (c : M.Code N k) (loss : Fin T.n → ℝ),
    M.err c x = ∑ w, T.μ w * loss w ∧
    (∀ w, loss w ≤ 1) ∧ (∀ w, k ≤ T.Y w → V.bad w = false → loss w = 0)

theorem Release.truncate {x : S} (hc : Cut V M x) (hN : 0 < N) (R : ℝ) :
    ∃ c : M.Code N ⌊(N:ℝ)*R⌋₊, M.err c x ≤ budget β N + T.short N R := by
  obtain ⟨c,z,hz,h1,h0⟩ := hc ⌊(N:ℝ)*R⌋₊
  refine ⟨c,le_trans ?_ (add_le_add (V.safe hN) le_rfl)⟩
  rw [hz,Release.risk,Run.short,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hp := T.nonneg w
  have hu := mul_le_of_le_one_right hp (h1 w)
  cases hv : V.bad w with
  | true =>
    simp only [↓reduceIte]
    split <;> linarith
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,zero_add]
    split
    · exact hu
    next hn =>
      have hk : ⌊(N:ℝ)*R⌋₊ ≤ T.Y w := Nat.floor_le_of_le (le_of_not_gt hn)
      rw [h0 w hk hv,mul_zero]

/-- A packet experiment is a family of finite response trees, their
single-frame laws and final verification flags. -/
structure Implementation (P : Library M) (β : ℝ) (x : S) where
  tree : ∀ N, Tree (P.design N)
  frames : PacketWindows P β x (fun N => (tree N).execute)
  finalCheck : ∀ N, Release β N (tree N).execute
  crop : ∀ N, 0 < N → Cut (finalCheck N) M x

variable {P : Library M} {x : S} (L : Implementation P β x)

def Implementation.threshold (R : ℝ) := Tendsto
  (packetShort P (fun N => (L.tree N).execute) R) atTop (𝓝 0)

def Implementation.rate : EReal := ⨆ R : ℝ, ⨆ _ : 0 ≤ R ∧ L.threshold R, (R:EReal)

theorem Implementation.fixed (hβ : 0 < β) {R : ℝ} (hR : 0 ≤ R) (h : L.threshold R) :
    M.fixed x R := by
  refine ⟨hR,?_⟩
  intro ε hε
  unfold Implementation.threshold at h
  have ht := (budget_zero hβ).add h
  rw [add_zero] at ht
  filter_upwards [ht.eventually (eventually_lt_nhds hε),eventually_gt_atTop (0:ℕ)]
    with N hn hN
  obtain ⟨c,hc⟩ := (L.finalCheck N).truncate (L.crop N hN) hN R
  exact ⟨c,lt_of_le_of_lt hc hn⟩

theorem Implementation.optimal (hβ : 0 < β) (hc : Covers P.menu) :
    L.rate = M.capacity x := by
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup_of_le r (le_iSup_of_le (L.fixed hβ hr.1 hr.2) le_rfl)
  · have hz : L.threshold 0 := by
      apply tendsto_const_nhds.congr
      intro N
      symm
      unfold packetShort Run.short
      apply sum_eq_zero
      intro w _
      rw [mul_zero,ite_eq_right (not_lt_of_ge (Nat.cast_nonneg _))]
    have h0 : 0 ≤ L.rate := le_iSup_of_le 0 (le_iSup_of_le ⟨le_rfl,hz⟩ (by simp))
    by_contra! h
    obtain ⟨r,hr,hc'⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hn := (EReal.coe_pos.mp (h0.trans_lt hr)).le
    have ht : L.threshold r := packet_high_probability P hβ hc L.frames hn hc'
    exact (not_le_of_gt hr) (le_iSup_of_le r (le_iSup_of_le ⟨hn,ht⟩ le_rfl))

/-- The same finite library is used for every input. The last conjunct
concerns the explicit allowance for a limited-workspace implementation.
The map implementationSize assigns a finite implementation cost to each library item. -/
theorem streaming (M : Delivery.Task S) [TopologicalSpace S] [SecondCountableTopology S]
    (hc : ∀ n k (c : M.Code n k), Continuous (M.err c)) (hβ : 0 < β)
    (implementationSize : Expert M → ℕ)
    (physical : ∀ P : Library M, ∀ x, Implementation P β x) :
    ∃ P : Library M, Covers P.menu ∧ P.footprint = (fun j => implementationSize (P.menu j)) ∧
      (∀ x, (∀ N, 0 < N → ((physical P x).finalCheck N).risk ≤ budget β N) ∧
        (physical P x).rate = M.capacity x) ∧
      Tendsto (fun N => (workspace β N:ℝ)/logs N) atTop (𝓝 ((1+β)/2)) := by
  obtain ⟨menu,hmenu⟩ := common_menu M hc
  let P : Library M := ⟨menu,fun j => implementationSize (menu j)⟩
  exact ⟨P,hmenu,rfl,fun x => ⟨fun N hN => ((physical P x).finalCheck N).safe hN,
    (physical P x).optimal hβ hmenu⟩,workspace_limit hβ⟩

end Packet
end UniversalDistillation
