module

public import UniversalDistillation.LastInvisible

/-!
# Gate-level bounds for filtered outputs

We separate the local physical inequalities on each refined branch
from their implications for a random output length. The bypass count
may vary with the branch. Error weights in the comparison experiments
are never charged to the nominal experiment more than once per input.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace LastFault
open Finset Real Filter
open scoped Topology

variable {H : Type*} [Fintype H]

def yieldMass (S : H → ℝ) (Y : H → ℕ) := ∑ t, S t*Y t
def atLeast (S : H → ℝ) (Y : H → ℕ) (k : ℕ) := ∑ t, if k ≤ Y t then S t else 0

theorem target_cost {S : H → ℝ} (hs : ∀ t, 0 ≤ S t) (Y : H → ℕ) (k : ℕ) :
    k*atLeast S Y k ≤ yieldMass S Y := by
  rw [atLeast,Finset.mul_sum,yieldMass]
  apply sum_le_sum
  intro t _
  split
  next h =>
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (hs t)
  next => rw [mul_zero]; exact mul_nonneg (hs t) (Nat.cast_nonneg _)

/-- Charging each bypass position once. The set of positions may include
one or both laboratories. -/
theorem bypass_cost {I : Type*} [Fintype I] (S : H → ℝ) (B : H → ℕ)
    (uses : I → H → Bool) (e : I → H → ℝ) {c ε : ℝ} (hc : 0 ≤ c)
    (count : ∀ t, (B t:ℝ) = ∑ i, if uses i t then (1:ℝ) else 0)
    (bound : ∀ i t, (if uses i t then S t else 0) ≤ c*e i t)
    (risk : ∀ i, ∑ t, e i t ≤ ε) :
    yieldMass S B ≤ Fintype.card I*(c*ε) := by
  have hh (i : I) : (∑ t, if uses i t then S t else 0) ≤ c*ε := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (risk i) hc)
    rw [Finset.mul_sum]
    exact sum_le_sum fun t _ => bound i t
  have hu := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hu
  simp only [yieldMass,count,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  exact hu

private theorem terminal_step {S F c : ℝ} {y b : ℕ} (hc : 0 < c) (hc' : c ≤ 1)
    (hs : 0 ≤ S) (ha : S ≤ (S+F)*c^(y-b)) :
    (1/c-1) * (S*y-S*b) ≤ F := by
  have h0 : 0 ≤ 1/c-1 := sub_nonneg.mpr ((one_le_div hc).mpr hc')
  have hp (k : ℕ) : 1+(k:ℝ)*(1/c-1) ≤ 1/c^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := mul_le_mul_of_nonneg_right ih (one_div_pos.mpr hc).le
      have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (1/c-1))
      rw [pow_succ,Nat.cast_succ]
      rw [one_div_mul_one_div] at he
      linarith only [he,h₁]
  have h1 : (y:ℝ)-(b:ℝ) ≤ (↑(y-b):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show y ≤ y-b+b by omega)
  have h := (div_le_iff₀ (pow_pos hc (y-b))).mpr ha
  rw [div_eq_mul_one_div S] at h
  linarith only [h,mul_le_mul_of_nonneg_left (hp (y-b)) hs,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 hs)]

theorem terminal_gate {f ε : ℝ} (hf : 0 < f) (hf' : f ≤ 15/16)
    (N : ℕ) (S F : H → ℝ) (Y B : H → ℕ) (hs : ∀ t, 0 ≤ S t)
    (hk : ∀ t, S t ≤ (S t+F t)*((1-f)/(1-4*f/5))^(Y t-B t))
    (hb : yieldMass S B ≤ 4*N*ε) (hr : (∑ t, F t) ≤ ε) :
    f/(5*(1-f)) * (yieldMass S Y-4*N*ε) ≤ ∑ t, F t ∧
    yieldMass S Y ≤ 4*N*ε+5*(1-f)*ε/f := by
  let c := (1-f)/(1-4*f/5)
  have ha : 0 < 1-f := by linarith
  have hd : 0 < 1-4*f/5 := by linarith
  have h₀ : 0 < c := div_pos ha hd
  have h₁ : c ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : 1/c-1 = f/(5*(1-f)) := by unfold c; field_simp; ring
  have ht := sum_le_sum (s := univ)
    (fun t _ => terminal_step h₀ h₁ (hs t) (hk t))
  rw [← Finset.mul_sum,sum_sub_distrib,he] at ht
  have h := (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl hb) (show 0 ≤ f/(5*(1-f)) by positivity)).trans ht
  refine ⟨h,?_⟩
  have h2 := h.trans hr
  unfold yieldMass
  field_simp at h2 ⊢
  linarith only [h2]

/-- The constant in the one-sided bound uses no asymptotic limit. -/
theorem tiny_output {g : ℝ}
    (h : g ≤ 4*1024*(1/(2:ℝ)^20)+5*(1-1/10000)*(1/(2:ℝ)^20)/(1/10000)) :
    g < 52/1000 := h.trans_lt (by norm_num)

/-- The two local comparison inequalities can involve arbitrary
postselection. S and F are the unconditional success and error charges
of a leaf. A and B' are the nonnegative local coefficients. -/
structure Filtered (c : ℝ) (m y b : ℕ) (S F : ℝ) where
  s₀ : ℝ
  f₀ : ℝ
  A : ℝ
  B' : ℝ
  clean : 0 ≤ f₀
  pos : 0 ≤ A
  ordered : B' ≤ A
  size : c*(m*(y:ℝ)-b) ≤ A
  success : S-s₀ ≤ F-f₀
  failure : A*s₀+(1-B')*f₀ ≤ F

theorem Filtered.branch {c S F : ℝ} {m y b : ℕ} (Q : Filtered c m y b S F)
    (hc : 0 ≤ c) (hs : 0 ≤ S) (hf : 0 ≤ F) (k : ℕ) :
    c*m*k*(if k ≤ y then S else 0)-c*(S*b) ≤ (1+c*m*k)*F := by
  have h : Q.A*(S-F) ≤ F := by
    linarith only [Q.failure,Q.clean,mul_le_mul_of_nonneg_left Q.success Q.pos,
      mul_le_mul_of_nonneg_right Q.ordered Q.clean]
  have hb := mul_nonneg hc (mul_nonneg hs (Nat.cast_nonneg (α := ℝ) b))
  split
  next hy =>
    by_cases ht : F ≤ S
    · have he := mul_le_mul_of_nonneg_left
        (sub_le_sub (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy)
          (Nat.cast_nonneg (α := ℝ) m)) (le_refl (b:ℝ))) hc
      have hh := mul_le_mul_of_nonneg_right (he.trans Q.size) (sub_nonneg.mpr ht)
      linarith only [hh,h,mul_nonneg hc (mul_nonneg hf (Nat.cast_nonneg (α := ℝ) b))]
    · linarith only [hb,hf,mul_le_mul_of_nonneg_left (le_of_not_ge ht)
        (show 0 ≤ c*m*k by positivity)]
  next =>
    rw [mul_zero,zero_sub]
    exact (neg_nonpos.mpr hb).trans (mul_nonneg (by positivity) hf)

theorem filtered_bound {c ε : ℝ} {m N : ℕ} (hc : 0 ≤ c)
    (S F : H → ℝ) (Y B : H → ℕ) (hs : ∀ t, 0 ≤ S t) (hf : ∀ t, 0 ≤ F t)
    (terms : ∀ t, Filtered c m (Y t) (B t) (S t) (F t))
    (hb : yieldMass S B ≤ 5*m*N*ε/3) (k : ℕ) :
    m*c*(k*atLeast S Y k-5*N*ε/3) ≤ (1+m*k*c)*∑ t, F t := by
  have hh := sum_le_sum (s := univ) (fun t _ => (terms t).branch hc (hs t) (hf t) k)
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hh
  unfold atLeast
  unfold yieldMass at hb
  linarith only [hh,mul_le_mul_of_nonneg_left hb hc]

def coefficient (f : ℝ) := 3*f/(15-16*f)

/-- One or two noisy laboratories can be charged using the same
refined-branch argument. The noise endpoint 15/16 is excluded here
because the coefficient is written as an odds ratio. -/
theorem gate_no_go {f ε : ℝ} {m N : ℕ} (h0 : 0 ≤ f) (h1 : f < 15/16)
    (S F : H → ℝ) (Y B : H → ℕ) (hs : ∀ t, 0 ≤ S t) (hf : ∀ t, 0 ≤ F t)
    (terms : ∀ t, Filtered (coefficient f) m (Y t) (B t) (S t) (F t))
    (hb : yieldMass S B ≤ 5*m*N*ε/3) (hr : (∑ t, F t) ≤ ε) (k : ℕ) :
    m*coefficient f*(k*atLeast S Y k-5*N*ε/3) ≤ (1+m*k*coefficient f)*ε := by
  have hc : 0 ≤ coefficient f := div_nonneg (by positivity) (by linarith)
  exact (filtered_bound hc S F Y B hs hf terms hb k).trans
    (mul_le_mul_of_nonneg_left hr (by positivity))

end LastFault
end UniversalDistillation
