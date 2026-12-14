module

public import UniversalDistillation.StartingLengths

/-!
# Vanishing costs with an arbitrary diverging packet multiplier

The verifier term is charged at the output size k of a single fixed
comparator. Replacing this k by a growing menu cap would lose the
arbitrarily slow divergence allowed for g.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Packet Memory Delivery
variable (A : Growth)

def Growth.admissible (β : ℝ) (N : ℕ) :=
  0 < N ∧ Sizes β N ∧ A.packet N = level N*A.g N ∧
  A.frame N = level N*A.packet N ∧ A.packet N ≤ Packet.size N ∧ w N ≤ A.frame N

theorem Growth.available {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ N in atTop, A.admissible β N := by
  filter_upwards [A.stage,sizes_eventually hβ,eventually_gt_atTop (0:ℕ)] with N h hs hn
  have he : w N ≤ level N := (le_self_pow₀ hs.1 (by decide : 2 ≠ (0:ℕ))).trans hs.2.2.1
  exact ⟨hn,hs,h.1,h.2.1,h.2.2.2.1,he.trans (Nat.cast_le.mpr h.2.2.2.2)⟩

def Growth.cost (β : ℝ) (N k : ℕ) := excess β N + 9/w N + A.toll β N k

theorem Growth.cost_zero {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Tendsto (fun N => A.cost β N k) atTop (𝓝 0) := by
  have h := ((excess_zero hβ).add (w_grows.const_div_atTop 9)).add (A.toll_zero β k)
  simp only [add_zero] at h
  exact h

variable {A} {N g b k : ℕ} {β : ℝ}

private theorem overhead (hs : A.admissible β N) (hβ : 0 < β)
    (hg : (g:ℝ)*w N ≤ 3*A.frame N) :
    g*((depth (A.packet N):ℝ)+3) ≤ (A.frame N:ℝ)*(excess β N + 9/w N) := by
  have hL := A.packet_pos N
  have he := hs.2.1
  have hP : depth (A.packet N) ≤ penalty N := by
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hL) (by
        rw [he.2.2.2.2.1]
        have h1 : A.packet N ≤ ((level N)^3)^3 := by
          refine hs.2.2.2.2.1.trans ?_
          rw [Packet.size,← pow_mul]
          exact pow_le_pow_right₀ (le_max_left 1 _) (by decide)
        exact_mod_cast h1))
      (Real.log_pos (by norm_num)).le
  have hw0 := zero_lt_one.trans_le he.1
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (A.frame_pos N)
  have hh := mul_le_mul hg (add_le_add (Nat.cast_le.mpr hP) (le_refl (3:ℝ)))
    (by positivity) (by positivity)
  unfold excess
  field_simp
  linarith only [hh,mul_pos hβ hp,hp]

private theorem packet_charge (hs : A.admissible β N) (hβ : 0 < β)
    (hb : b ≤ A.frame N) :
    (A.packet N:ℝ) + 2*A.menuQ β N*b*k/(A.packet N:ℝ) ≤
      A.frame N*A.toll β N k := by
  have hq := ((Nat.cast_le (α := ℝ)).mpr
    (A.register_bound β hs.1).2).trans hs.2.1.2.2.2.2.2
  have hb' : (b:ℝ) ≤ A.frame N := Nat.cast_le.mpr hb
  have hl : 0 < (level N:ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
  have hg : 0 < (A.g N:ℝ) := Nat.cast_pos.mpr (A.positive N)
  have hp : 0 < (A.packet N:ℝ) := Nat.cast_pos.mpr (A.packet_pos N)
  have he : (A.frame N:ℝ) = level N*(A.packet N:ℝ) := by
    rw [hs.2.2.2.1,Nat.cast_mul]
  rw [Growth.toll,mul_add]
  apply add_le_add
  · rw [he,← mul_div_assoc,mul_one,mul_div_cancel_left₀ _ hl.ne']
  · have hh := mul_le_mul hq hb' (by positivity) (by positivity)
    rw [hs.2.2.1,Nat.cast_mul]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k)]

def Partitioned (T : Batches b k (A.packet N) (depth (A.packet N))) :=
  (∀ i, 1 ≤ (T.group i).b) ∧
  ∃ Z : Finset (Fin T.G), Z.card ≤ 1 ∧
    ∀ i, i ∉ Z → w N/2 ≤ (T.group i).b

private theorem group_count (T : Batches b k (A.packet N) (depth (A.packet N)))
    (h : Partitioned T) (hb : b ≤ A.frame N) (hs : A.admissible β N) :
    (T.G:ℝ)*w N ≤ 3*A.frame N := by
  obtain ⟨_,Z,hz,hg⟩ := h
  have hh (i : Fin T.G) :
      w N/2 ≤ (T.group i).b + (if i ∈ Z then w N/2 else 0) := by
    split
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    next h => simpa using hg i h
  have ht := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
    ← Nat.cast_sum,T.count,← sum_filter] at ht
  have hs' : (univ.filter (fun i : Fin T.G => i ∈ Z)) = Z := by ext i; simp
  rw [hs',sum_const,nsmul_eq_mul] at ht
  have hc := mul_le_of_le_one_left (show 0 ≤ w N/2 from half_pos
    (zero_lt_one.trans_le hs.2.1.1) |>.le) (show (Z.card:ℝ) ≤ 1 by exact_mod_cast hz)
  linarith only [ht,hc,hs.2.2.2.2.2,(Nat.cast_le.mpr hb : (b:ℝ) ≤ A.frame N)]

theorem site_charge (T : Batches b k (A.packet N) (depth (A.packet N)))
    (hg : Partitioned T) (hβ : 0 < β) (hs : A.admissible β N)
    (hb : b ≤ A.frame N) {e : ℝ} (hm : T.marginals e) :
    T.shortfall (A.menuQ β N) / A.frame N ≤
      b/(A.frame N:ℝ)*(1+2*k*e)+A.cost β N k := by
  have he := T.expected (A.menuQ β N) (A.packet_pos N) (depth_power (A.packet_pos N)) hm
  have h₁ := overhead hs hβ (group_count T hg hb hs)
  have h₂ := packet_charge (k := k) hs hβ hb
  have hf := Nat.cast_pos (α := ℝ) |>.mpr (A.frame_pos N)
  rw [Growth.cost,div_mul_eq_mul_div,div_le_iff₀ hf,add_mul,div_mul_cancel₀ _ hf.ne']
  linarith only [he,h₁,h₂]

end Controller
end UniversalDistillation
