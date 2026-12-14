module

public import UniversalDistillation.Assembly

/-!
# The converse for capped means on an ergodic input

If a capped mean exceeded the fixed-length benchmark along any
subsequence, choose one sufficiently large tile from that subsequence.
Disjoint repetitions and a fresh prefix-list decoder would give a fixed
protocol at every sufficiently large target length, with arbitrarily small
error. The error tolerance is chosen before the tile length.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

def repeats (n N : ℕ) := (N-n)/(n*n)

theorem repetitions_grow {n : ℕ} (hn : 0 < n) : Tendsto (repeats n) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (a*(n*n)+n)] with N h
  rw [repeats,Nat.le_div_iff_mul_le (by positivity)]
  omega

theorem repetitions_fit {n N : ℕ} (hn : n ≤ N) : n*n*repeats n N+n ≤ N := by
  have h := Nat.div_mul_le_self (N-n) (n*n)
  rw [repeats,Nat.mul_comm (n*n)]
  omega

private theorem repetitions_waste {n : ℕ} (hn : 0 < n) (N : ℕ) :
    (N:ℝ) ≤ n*((n:ℝ)*repeats n N) + ((n:ℝ)*n+n) := by
  have h := Nat.lt_div_mul_add (a := N-n) (show 0 < n*n by positivity)
  have h' : N ≤ n*(n*repeats n N) + (n*n+n) := by
    rw [repeats,← Nat.mul_assoc,Nat.mul_comm (n*n)]
    omega
  exact_mod_cast h'

/-- Sufficient integer budget at all large total input lengths. -/
theorem repetitions_budget {n C : ℕ} (hn : 0 < n) {R z d τ : ℝ}
    (hr : 0 ≤ R) (hd : 0 < d) (hz : R+4*d ≤ z) (hτ : 2*C*τ ≤ d)
    (hc : 1 ≤ n*d) (s : ℕ) :
    ∀ᶠ N : ℕ in atTop,
    let a := repeats n N
    (⌊(N:ℝ)*R⌋₊:ℝ)+s+(n*(a:ℝ))*(1+2*n*C*τ) ≤ n*(n*(a:ℝ))*(z-d) := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hf := (tendsto_natCast_atTop_atTop.comp (repetitions_grow hn)).atTop_mul_const
    (show (0:ℝ) < n*(n*d) by positivity)
  filter_upwards [hf.eventually (eventually_ge_atTop
    (((n:ℝ)*n+n)*R+s))] with N h
  let a := repeats n N
  have h' : ((n:ℝ)*n+n)*R+s ≤ (a:ℝ)*(n*(n*d)) := h
  have h1 := mul_le_mul_of_nonneg_right (repetitions_waste hn N) hr
  have h2 := mul_le_mul_of_nonneg_left hz (show 0 ≤ (n:ℝ)*(n*(a:ℝ)) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hτ (show 0 ≤ (n:ℝ)*(n*(a:ℝ)) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hc (show 0 ≤ (n:ℝ)*a by positivity)
  have h5 := Nat.floor_le (show 0 ≤ (N:ℝ)*R by positivity)
  change (N:ℝ)*R ≤ (n*((n:ℝ)*a) + ((n:ℝ)*n+n))*R at h1
  change (⌊(N:ℝ)*R⌋₊:ℝ)+s+(n*(a:ℝ))*(1+2*n*C*τ) ≤ n*(n*(a:ℝ))*(z-d)
  linarith only [h',h1,h2,h3,h4,h5]

variable {S : Type*} {M : Task S} {P : Portfolio M}
  {T : ∀ N, Run (P.design N)}

def capped (T : ∀ N, Run (P.design N)) (C n : ℕ) :=
  ∑ w, (T n).μ w*((min ((T n).Y w) (n*C):ℕ)/(n:ℝ))

theorem capped_bounds {C n : ℕ} (hn : 0 < n) :
    0 ≤ capped T C n ∧ capped T C n ≤ C := by
  constructor
  · exact sum_nonneg (fun w _ => mul_nonneg ((T n).nonneg w) (by positivity))
  · have ht : (∑ w, (T n).μ w*(C:ℝ)) = C := by
      rw [← Finset.sum_mul,(T n).total,one_mul]
    refine le_trans (sum_le_sum ?_) ht.le
    intro w _
    apply mul_le_mul_of_nonneg_left _ ((T n).nonneg w)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
    exact_mod_cast min_le_right _ _

/-- The data required to repeat a *single* capped finite protocol.
The final two fields are the two-point identity of disjoint outcomes
and closure of the physical operations under a fresh prefix hash. -/
structure Repeatable (M : Task S) (x : S) (n C : ℕ) (z H : ℝ) where
  G : Type
  [normed : NormedAddCommGroup G]
  [space : InnerProductSpace ℝ G]
  [complete : CompleteSpace G]
  U : G →ₗᵢ[ℝ] G
  v : G
  centered : ∀ w, U w = w → inner ℝ v w = 0
  law : ∀ a, Repetition n a C
  errors : ∀ a, (law a).reliable H
  correlations : ∀ a, (law a).moments U v z
  assemble : ∀ a N, n*n*a+n ≤ N → Assembles (law a) M x N

attribute [instance] Repeatable.normed Repeatable.space Repeatable.complete

def ErgodicInput (x : S) (V : ∀ N, Verified (T N) (P.clock.s N)) : Prop :=
  ∀ n C : ℕ, 0 < n → 0 < C →
    Nonempty (Repeatable M x n C (capped T C n) (V n).risk)

private theorem small_hash {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ 1/(2:ℝ)^s < ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨s,hs,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (eventually_lt_nhds hε))).exists
  exact ⟨s,hs,by simpa [div_pow] using he⟩

theorem fixed_of_capped_excess {x : S} {V : ∀ N, Verified (T N) (P.clock.s N)}
    (h : ErgodicInput x V) {C : ℕ} (hC : 0 < C)
    {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hex : ∃ᶠ n in atTop, R+4*d ≤ capped T C n) : M.fixed x R := by
  refine ⟨hR,?_⟩
  intro ε hε
  have hthird : 0 < ε/3 := by positivity
  let τ := d/(2*C)
  have hτ : 0 < τ := by unfold τ; positivity
  have ht : 2*C*τ ≤ d := by unfold τ; field_simp; exact le_rfl
  obtain ⟨s,hs,hs'⟩ := small_hash hthird
  have h1 := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).div_const τ
  simp only [div_pow,one_pow,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_div] at h1
  have h2 := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  obtain ⟨n,hz,hn,hf,hg⟩ := (hex.and_eventually ((eventually_gt_atTop (0:ℕ)).and
    ((h2.eventually (eventually_ge_atTop 1)).and
    (h1.eventually (eventually_lt_nhds hthird))))).exists
  obtain ⟨Q⟩ := h n C hn hC
  have hb := capped_bounds (T := T) (C := C) hn
  have hv := (variance_zero Q.U Q.v hn Q.law hb.1 hb.2 Q.centered Q.correlations).div_const (d^2)
  rw [zero_div] at hv
  have hsmall := (hv.comp (repetitions_grow hn)).eventually (eventually_lt_nhds hthird)
  have hh := lt_of_le_of_lt
    (div_le_div_of_nonneg_right (all_input_bound n hn (V n)) hτ.le) hg
  filter_upwards [hsmall,(repetitions_grow hn).eventually (eventually_gt_atTop 0),
    repetitions_budget hn hR hd hz ht hf s,eventually_ge_atTop n] with N hvs ha hbudget hnN
  obtain ⟨c,hc⟩ := assemble_fixed (Q.law (repeats n N))
    (Q.assemble _ N (repetitions_fit hnN)) hn ha hs hτ hd (Q.errors _) hbudget
  refine ⟨c,lt_of_le_of_lt hc ?_⟩
  change (Q.law (repeats n N)).variance (capped T C n)/d^2 < ε/3 at hvs
  linarith only [hs',hh,hvs]

/-- The cap C is an integer number of pairs per site. These caps already
suffice to exclude every fixed upper tail of the rate. -/
theorem capped_converse {x : S} {V : ∀ N, Verified (T N) (P.clock.s N)}
    (h : ErgodicInput x V) {C : ℕ} (hC : 0 < C)
    {D : ℝ} (hD : M.capacity x = (D:EReal)) {b : ℝ} (hb : D < b) :
    ∀ᶠ n in atTop, capped T C n < b := by
  have h0 : 0 ≤ D := by
    rw [← EReal.coe_le_coe_iff,← hD]
    exact le_iSup_of_le 0 (le_iSup_of_le (M.fixed_zero x) le_rfl)
  by_contra hbad
  have hfreq : ∃ᶠ n in atTop, b ≤ capped T C n := by
    intro hf
    exact hbad (hf.mono fun _ hn => lt_of_not_ge hn)
  let R := (D+b)/2
  let d := (b-D)/8
  have hn : D < R := by unfold R; linarith
  have he : 0 < d := by unfold d; linarith
  have hfix := fixed_of_capped_excess h hC (h0.trans hn.le) he
    (hfreq.mono fun n h' => by unfold R d; linarith)
  have hcap : (R:EReal) ≤ M.capacity x := le_iSup_of_le R (le_iSup_of_le hfix le_rfl)
  rw [hD] at hcap
  exact (not_le_of_gt hn) (EReal.coe_le_coe_iff.mp hcap)

end Delivery
end UniversalDistillation
