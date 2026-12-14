module

public import UniversalDistillation.MemoryScale

/-!
# Necessary coherent memory at polynomial risk

The input family has one finite hidden-mark law at each length.
The marking exponent and successful rate belong to one fixed source.
Different sources may be used when the two constants approach their
endpoints. The physical quantum-memory cuts enter through their finite
Schmidt decompositions.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Memory
open Finset Real Filter Online
open scoped Topology

def budget (β : ℝ) (N : ℕ) := 1/(N:ℝ)^β

theorem budget_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (budget β) atTop (𝓝 0) :=
  ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).const_div_atTop 1

/-- No asymptotic estimate on overloads is assumed. These are the two
Schmidt budgets for one realized history and one hidden word. -/
structure MarkedRun (N b m q : ℕ) (r ε t p : ℝ) where
  leaves : ℕ
  w : Fin leaves → Marks (Fin m) → ℝ
  e : Fin leaves → Marks (Fin m) → ℝ
  Y : Fin leaves → Fin m → ℕ
  nonnegative : ∀ h z, 0 ≤ w h z
  errors : ∀ h z, 0 ≤ e h z
  total : (∑ h, weight w h) = 1
  compare : ∀ h, Odds (w h) r
  markedRank : ∀ h (z : Marks (Fin m)) i, z i = true →
    Schmidt (2*q) (Y h i) (w h z-e h z) (e h z)
  allRank : ∀ h z i, Schmidt (b+2*q) (Y h i) (w h z-e h z) (e h z)
  risk : (∑ h, ∑ z, e h z) ≤ ε
  delivery : p = success w Y (N*t)

structure SourceTest (q : ℕ → ℕ) (β α R : ℝ) where
  θ : ℝ
  c : ℝ
  positive : 0 < θ
  atMostOne : θ ≤ 1
  prior : 0 < c
  margin : 0 < exponent α θ β
  probability : ℕ → ℝ
  reliable : Tendsto probability atTop (𝓝 1)
  experiment : ∀ᶠ N in atTop, Nonempty
    (MarkedRun N (width α N) (segments α N) (q N) (c*θ^(width α N))
      (budget β N) R (probability N))

private theorem normalized {N b m q : ℕ} {r β R p : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hR : 0 ≤ R)
    (T : MarkedRun N b m q r (budget β N) R p) :
    R*(p-2*budget β N) - 2*((m*(b:ℝ)/N)*budget β N +
      (b:ℝ)/((N:ℝ)^(β+1)*r)) ≤ 2*m*q/(N:ℝ) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have ht := finite_memory T.w T.e T.Y hr (mul_nonneg hn.le hR) T.nonnegative
    T.errors T.total.le T.compare T.markedRank T.allRank T.risk
  rw [Fintype.card_fin,← T.delivery] at ht
  rw [Real.rpow_add hn,Real.rpow_one]
  have hpow := Real.rpow_pos_of_pos hn β
  have he : (b:ℝ)/((N:ℝ)^β*N*r) = (b:ℝ)*budget β N*(1/r)/N := by
    unfold budget
    field_simp
  rw [he]
  field_simp at ht ⊢
  linarith only [ht]

/-- A single admissible source family yields the lower coefficient αR/2
for q divided by log₂ N. -/
theorem source_lower {q : ℕ → ℕ} {β α R : ℝ} (hβ : 0 < β) (hα : 0 < α) (hr : 0 < R)
    (T : SourceTest q β α R) {t : ℝ} (ht : t < α*R/2) :
    ∀ᶠ N in atTop, t*logs N ≤ q N := by
  let r := fun N => T.c*T.θ^(width α N)
  have hθ := T.positive
  have hc := T.prior
  have hz := marks_vanish hα hθ T.atMostOne hc T.margin r (Eventually.of_forall fun _ => le_rfl)
  have he := budget_zero hβ
  have hf := ((T.reliable.sub (he.const_mul 2)).const_mul R).sub
    ((((cover_limit hα).mul he).add hz).const_mul 2)
  simp only [mul_zero,sub_zero,mul_one,zero_add] at hf
  have hu := ((cover_limit hα).div (width_limit hα) hα.ne').const_mul (2*t)
  have hgap : (2*t)*(1/α) < R := by
    field_simp
    linarith only [ht]
  have hlt := hu.eventually_lt hf hgap
  filter_upwards [hlt,T.experiment,width_large hα,eventually_gt_atTop (0:ℕ),
    logs_grow.eventually (eventually_gt_atTop 0)] with N hn hT hw hN hlog
  obtain ⟨trial⟩ := hT
  have hnorm := normalized hN (by positivity : 0 < T.c*T.θ^(width α N)) hr.le trial
  have hne : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hwe : 0 < (width α N:ℝ) := Nat.cast_pos.mpr hw
  have hh : 2*t*(cover α N / ((width α N:ℝ)/logs N)) <
      (2:ℝ)*segments α N*q N/N := lt_of_lt_of_le hn hnorm
  have hs : 0 < (segments α N:ℝ) := by
    have hle : (N:ℝ)/width α N ≤ (segments α N:ℝ) := Nat.le_ceil _
    exact lt_of_lt_of_le (by positivity) hle
  unfold cover at hh
  field_simp at hh
  linarith only [hh]

/-- The universal lower constant is (1+β)/2, and is 3/2 at risk N⁻².
The family premise may choose a different process for each fixed pair
of test parameters α and R. -/
theorem universal_lower {q : ℕ → ℕ} {β : ℝ} (hβ : 0 < β)
    (source : ∀ α R : ℝ, 0 < α → α < 1+β → 0 < R → R < 1 →
        Nonempty (SourceTest q β α R))
    {t : ℝ} (ht : t < (1+β)/2) : ∀ᶠ N in atTop, t*logs N ≤ q N := by
  by_cases h : t ≤ 0
  · filter_upwards [logs_grow.eventually (eventually_ge_atTop 0)] with N hN
    exact (mul_nonpos_of_nonpos_of_nonneg h hN).trans (Nat.cast_nonneg _)
  let α := ((1+β)+2*t)/2
  have ha : 0 < α := by unfold α; linarith
  have ha' : α < 1+β := by unfold α; linarith
  have ha'' : 2*t < α := by unfold α; linarith
  let R := (1+2*t/α)/2
  have hr : 0 < R := by
    have ht' := lt_of_not_ge h
    unfold R
    positivity
  have hr' : R < 1 := by
    unfold R
    have hh := (div_lt_one ha).mpr ha''
    linarith
  obtain ⟨T⟩ := source α R ha ha' hr hr'
  apply source_lower hβ ha hr T
  unfold R
  field_simp
  linarith only [ha'']

end Memory
end UniversalDistillation
