module

public import UniversalDistillation.PhaseProfile

/-!
# Merging cumulative length tables

For each word, take the pointwise maximum of the cumulative proposals
over a finite set of source classes. The merged row dominates every
individual tail. Summation by parts bounds its dyadic cost by the sum
of the original costs, even if the maximizing class changes with level.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace UniversalDistillation
namespace Phase
open Finset Pauli

variable {K : ℕ} {D : Type*} [Fintype D] [Nonempty D]

structure Ladder (K : ℕ) (F : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 1 ≤ j → j ≤ K+1 → 0 ≤ F j
  initial : F 1 ≤ 1
  decreasing : ∀ j, 1 ≤ j → j ≤ K → F (j+1) ≤ F j
  terminal : F (K+1) = 0

def increments (K : ℕ) (F : ℕ → ℝ) (i : Fin K) := F (i.val+1) - F (i.val+2)

def price (K : ℕ) (F : ℕ → ℝ) := ∑ i : Fin K, (2:ℝ)^(i.val+1)*increments K F i

variable {F : ℕ → ℝ}

theorem Ladder.payoff (h : Ladder K F) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ K+1) :
    (∑ i, increments K F i * atLeast K r i) = F r := by
  let G := fun i => F (max r (i+1))
  have ht := sum_range_sub' G K
  rw [Finset.sum_range] at ht
  have h₁ : G 0 = F r := by simp [G,max_eq_left hr]
  have h₂ : G K = 0 := by simp [G,max_eq_right hr',h.terminal]
  rw [h₁,h₂,sub_zero] at ht
  refine Eq.trans ?_ ht
  apply sum_congr rfl
  intro i _
  by_cases hi : r ≤ i.val+1
  · simp [increments,atLeast,G,hi,max_eq_right (show r ≤ i.val+2 by omega)]
  · have h3 : i.val+2 ≤ r := by omega
    simp [increments,atLeast,G,hi,max_eq_left (Nat.le_of_not_ge hi),max_eq_left h3]

theorem Ladder.row_mass (h : Ladder K F) : ∑ i, increments K F i ≤ 1 := by
  have ht := h.payoff (r := 1) le_rfl (by omega)
  simpa [atLeast] using ht.trans_le h.initial

theorem Ladder.price_eq (h : Ladder K F) :
    price K F = F 1 + ∑ j ∈ range K, (2:ℝ)^j*F (j+1) := by
  have ht := sum_range_sub' (fun j => (2:ℝ)^j*F (j+1)) K
  simp only [h.terminal,mul_zero,pow_zero,one_mul,sub_zero] at ht
  rw [price,← ht,← sum_add_distrib,Finset.sum_range]
  apply sum_congr rfl
  intro i _
  rw [increments,pow_succ]
  ring

def envelope (P : D → ℕ → ℝ) (r : ℕ) := univ.sup' univ_nonempty (fun i => P i r)

theorem below_envelope (P : D → ℕ → ℝ) (r : ℕ) (d : D) : P d r ≤ envelope P r :=
  le_sup' (fun i => P i r) (mem_univ d)

theorem envelope_ladder {P : D → ℕ → ℝ} (h : ∀ d, Ladder K (P d)) :
    Ladder K (envelope P) := by
  constructor
  · intro j hj hj'
    obtain ⟨d⟩ := (inferInstance : Nonempty D)
    exact ((h d).nonneg j hj hj').trans (below_envelope P j d)
  · exact sup'_le _ _ (fun d _ => (h d).initial)
  · intro j hj hj'
    exact sup'_le _ _ (fun d _ => ((h d).decreasing j hj hj').trans (below_envelope P j d))
  · simp [envelope,fun d => (h d).terminal]

theorem merge_price {P : D → ℕ → ℝ} (h : ∀ d, Ladder K (P d)) :
    price K (envelope P) ≤ ∑ d, price K (P d) := by
  have upper (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ K+1) : envelope P j ≤ ∑ d, P d j :=
    sup'_le _ _ (fun d hd => single_le_sum (fun i _ => (h i).nonneg j hj hj') hd)
  rw [(envelope_ladder h).price_eq]
  simp only [fun d => (h d).price_eq,sum_add_distrib]
  refine add_le_add (upper 1 le_rfl (by omega)) ?_
  rw [sum_comm (s := (univ : Finset D))]
  apply sum_le_sum
  intro j hj
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (upper (j+1) (Nat.succ_pos _) (by
    have := mem_range.mp hj
    omega)) (by positivity)

def merged (P : D → Word K → ℕ → ℝ) (w : Word K) :=
  increments K (envelope (fun d => P d w))

theorem merged_table {ε : ℝ} (hK : 0 < K) (hε : ε ≤ 1)
    (P : D → Word K → ℕ → ℝ) (h : ∀ d w, Ladder K (P d w))
    (hb : (∑ d, ∑ w, price K (P d w)) ≤ 2^K*ε) :
    (∀ x : Label K, decoderRisk (rows (merged P)) x ≤ ε) ∧
    ∀ (w : Word K) (r : ℕ), 1 ≤ r → r ≤ K → ∀ d,
    (1-ε)*P d w r ≤ earned (rows (merged P)) (0,w) (Fin.cases 0 (atLeast K r)) := by
  have he (w : Word K) : Ladder K (envelope (fun d => P d w)) :=
    envelope_ladder (fun d => h d w)
  have ha (w : Word K) (i : Fin K) : 0 ≤ merged P w i :=
    sub_nonneg.mpr ((he w).decreasing _ (Nat.succ_pos _) i.isLt)
  have hcost : (∑ w, ∑ i, (2:ℝ)^(i.val+1)*merged P w i) ≤ 2^K*ε := by
    rw [sum_comm] at hb
    exact le_trans (sum_le_sum (fun w _ => merge_price (fun d => h d w))) hb
  have ht := phase_table hK (merged P) ha (fun w => (he w).row_mass) hcost
  refine ⟨ht.1,?_⟩
  intro w r hr hr' d
  have hu (i : Fin K) : 0 ≤ atLeast K r i := by unfold atLeast; split <;> norm_num
  refine le_trans ?_ (ht.2 w (atLeast K r) hu)
  unfold merged
  rw [(he w).payoff hr (by omega)]
  exact mul_le_mul_of_nonneg_left (below_envelope (fun i => P i w) r d) (sub_nonneg.mpr hε)

end Phase
end UniversalDistillation
