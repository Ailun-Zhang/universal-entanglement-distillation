module

public import UniversalDistillation.DeliveryBound

/-!
# Irreversible switching from a direct verifier to a learned menu

Run the direct expert until a frame misses its deterministic target.
Only then activate the ordinary menu. Disabled frames are represented
inside the original controller by unused virtual arm draws and zero
feedback. The observed number of pairs is always the physical delivery.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Controller
open Finset Real Filter Online
open scoped Topology

open Delivery
variable {D : Design} {T : Run D}

structure Switch (T : Run D) where
  active : ℕ → Fin T.n → Bool
  direct : ℕ → Fin T.n → ℕ
  target : ℕ
  cap : target ≤ D.B
  start : ∀ w, active 0 (T.hist 0 w) = false
  step : ∀ t, t < D.m → ∀ w,
    active (t+1) (T.hist (t+1) w) =
      (active t (T.hist t w) || decide (direct t w < target))
  idle : ∀ t, t < D.m → ∀ w, active t (T.hist t w) = false → T.paid t w = 0

variable (S : Switch T)

def Switch.on (t : ℕ) (w : Fin T.n) := S.active t (T.hist t w)
def Switch.delivered (t : ℕ) (w : Fin T.n) :=
  if S.on t w then T.paid t w else S.direct t w
def Switch.total (w : Fin T.n) := ∑ t ∈ range D.m, S.delivered t w
def Switch.rate := (S.target:ℝ)/D.B
def Switch.foregone := 1-S.rate
def Switch.short (N : ℕ) (R : ℝ) :=
  ∑ w, if (S.total w:ℝ) < N*R then T.μ w else 0

/-- Exactly one transition is possible on any full trajectory. -/
def Switch.fire (t : ℕ) (w : Fin T.n) : ℝ :=
  if S.on t w = false ∧ S.direct t w < S.target then 1 else 0

theorem Switch.fire_once (w : Fin T.n) :
    (∑ t ∈ range D.m, S.fire t w) = if S.on D.m w then 1 else 0 := by
  let q := fun t => if S.on t w then (1:ℝ) else 0
  have h (t : ℕ) (ht : t ∈ range D.m) : S.fire t w = q (t+1)-q t := by
    unfold q Switch.fire Switch.on
    rw [S.step t (mem_range.mp ht) w]
    cases S.active t (T.hist t w) <;> by_cases hx : S.direct t w < S.target <;> simp [hx]
  rw [sum_congr rfl h,sum_range_sub]
  simp [q,Switch.on,S.start]

theorem Switch.perfect (w : Fin T.n)
    (h : ∀ t, t < D.m → S.on t w = false → S.target ≤ S.direct t w) :
    (∀ t, t ≤ D.m → S.on t w = false) ∧ D.m*S.target ≤ S.total w := by
  have hv (t : ℕ) (ht : t ≤ D.m) : S.on t w = false := by
    induction t with
    | zero => exact S.start w
    | succ t ih =>
      have h0 := ih (by omega)
      have hh := h t ht h0
      change S.active t (T.hist t w) = false at h0
      unfold Switch.on
      rw [S.step t ht w]
      simp [h0,not_lt_of_ge hh]
  refine ⟨hv,?_⟩
  have he (t : ℕ) (ht : t ∈ range D.m) : S.target ≤ S.delivered t w := by
    have ha := hv t (mem_range.mp ht).le
    simpa [Switch.delivered,ha] using h t (mem_range.mp ht) ha
  simpa [Switch.total] using sum_le_sum he

theorem Switch.freeze {t : ℕ} (ht : t < D.m) (w : Fin T.n) (hw : S.on t w = false)
    (j : Fin D.J) : T.x w t j = 0 := by
  simp [Run.x,ht,S.idle t ht w hw,feedback]

def Switch.residual (j : Fin D.J) (t : ℕ) (w : Fin T.n) :=
  if S.on t w then T.residual j t w else 0

def Switch.loss (j : Fin D.J) (t : ℕ) (w : Fin T.n) :=
  if S.on t w then T.loss j t w else 0

def Switch.gap (j : Fin D.J) (t : ℕ) (i : Fin T.n) :=
  if S.active t i then T.gap t i j else 0

def Switch.credit (j : Fin D.J) (w : Fin T.n) (t : ℕ) :=
  if S.on t w then (0:ℝ) else D.rate j

theorem Switch.credit_identity (j : Fin D.J) (w : Fin T.n) :
    cumulative (S.residual j) D.m w + cumulative (S.loss j) D.m w +
      ((∑ t ∈ range D.m, T.x w t j)+(∑ t ∈ range D.m, S.credit j w t)) =
        D.m*D.rate j := by
  unfold cumulative
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range D.m, D.rate j := by
      apply sum_congr rfl
      intro t ht
      cases hh : S.on t w
      · simp [Switch.residual,Switch.loss,Switch.credit,hh,S.freeze (mem_range.mp ht) w hh j]
      · simp only [Switch.residual,Switch.loss,Switch.credit,hh,↓reduceIte,Run.residual,
          Run.loss,Run.x,feedback,mem_range.mp ht]
        ring
    _ = _ := by simp

private theorem record (j : Fin D.J) (hj : D.rate j ≤ 1) (w : Fin T.n) (t : ℕ)
    (ht : t ∈ range D.m) :
    (T.paid t w/D.B:ℝ) + (1-D.γ)*S.credit j w t - S.foregone - S.fire t w ≤
      (S.delivered t w/D.B:ℝ) := by
  have hb := Nat.cast_pos (α := ℝ) |>.mpr D.sites
  have hn : 0 ≤ S.foregone := sub_nonneg.mpr ((div_le_one hb).mpr (Nat.cast_le.mpr S.cap))
  have h1 : (1-D.γ)*D.rate j ≤ 1 :=
    (mul_le_of_le_one_left (D.rate_bounds j).1 (sub_le_self _ D.explore.le)).trans hj
  cases he : S.on t w with
  | true =>
    simp only [Switch.delivered,Switch.credit,Switch.fire,he,↓reduceIte,Bool.true_eq_false,
      false_and,mul_zero]
    linarith only [hn]
  | false =>
    have h0 := S.idle t (mem_range.mp ht) w he
    simp only [Switch.delivered,Switch.credit,Switch.fire,he,↓reduceIte,Bool.false_eq_true,
      true_and,h0,Nat.cast_zero,zero_div]
    split
    next =>
      linarith only [h1,hn,show (0:ℝ) ≤ S.direct t w/D.B by positivity]
    next h =>
      unfold Switch.foregone Switch.rate
      linarith only [h1,div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (le_of_not_gt h)) hb.le]

theorem Switch.path_bound (j : Fin D.J) (hj : D.rate j ≤ 1) (w : Fin T.n) :
    (1-D.γ)*(((∑ t ∈ range D.m, T.x w t j)+(∑ t ∈ range D.m, S.credit j w t))-D.regret)
      - D.m*S.foregone - 1 ≤ (S.total w:ℝ)/D.B := by
  have hp := sum_le_sum (s := range D.m) (record S j hj w)
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul] at hp
  have he : (∑ t ∈ range D.m, S.fire t w) ≤ 1 := by rw [S.fire_once]; split <;> norm_num
  have hw := T.path_bound w j
  simp only [Run.Y,Switch.total,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul] at hw hp ⊢
  linarith only [hw,hp,he]

end Controller
end UniversalDistillation
