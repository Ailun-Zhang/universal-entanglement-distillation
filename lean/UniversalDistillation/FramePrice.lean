module

public import UniversalDistillation.Portfolio

/-!
# The price of separating verified frames

The physical inputs here are the branchwise comparison of the original
law with a single replaced frame, and the Bell overlap bound on that
frame under replacement. We keep the joint mass of success on all
frames. Unsuccessful runs are assigned zero reward in Jensen's inequality.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

variable {W I : Type*} [Fintype W] [Fintype I]

def framePrice (b : ℕ) (ε : ℝ) := log (1+2^b*ε)/log 2
def frameRate (b : ℕ) (ε : ℝ) := framePrice b ε / b

/-- The distributions p and q describe joint branch and all-pass events.
z is the replacement error mass. Only that one replaced experiment pays
the common risk allowance. -/
theorem replacement_moment (p q z : W → ℝ) (Y : W → ℕ) {b : ℕ} {ε : ℝ}
    (dom : ∀ w, p w ≤ 2^b*q w)
    (sep : ∀ w, ((2:ℝ)^(Y w)-1)*q w ≤ z w)
    (safe : (∑ w, z w) ≤ ε) :
    (∑ w, p w*((2:ℝ)^(Y w)-1)) ≤ 2^b*ε := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left safe (by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro w _
  have hf : 0 ≤ (2:ℝ)^(Y w)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right (dom w) hf,
    mul_le_mul_of_nonneg_left (sep w) (show 0 ≤ (2:ℝ)^b by positivity)]

private theorem tangent (t y : ℝ) :
    exp t*(1 + (y-t)) ≤ exp y := by
  rw [add_comm,← le_div_iff₀' (exp_pos t),← exp_sub]
  exact Real.add_one_le_exp _

/-- Jensen with a missing mass at zero. -/
theorem weighted_frame (p : W → ℝ) (Y : W → ℕ) {b : ℕ} {ε : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hm : (∑ w, p w) ≤ 1)
    (he : (∑ w, p w*((2:ℝ)^(Y w)-1)) ≤ 2^b*ε) :
    (∑ w, p w*Y w) ≤ framePrice b ε := by
  let t := (∑ w, p w*Y w)*log 2
  have hh (w : W) : p w*(exp t*(1-t)-1) + p w*Y w*(exp t*log 2) ≤
      p w*((2:ℝ)^(Y w)-1) := by
    have ht := tangent t ((Y w:ℝ)*log 2)
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (hp w)]
  have hsum := (sum_le_sum (s := univ) (fun w _ => hh w)).trans he
  rw [sum_add_distrib,← sum_mul,← sum_mul] at hsum
  have hz := tangent t 0
  rw [Real.exp_zero,zero_sub,← sub_eq_add_neg] at hz
  have hu := mul_le_mul_of_nonpos_right hm (sub_nonpos.mpr hz)
  have ht : (∑ w, p w*Y w)*(exp t*log 2) = t*exp t := by unfold t; ring
  have hj : exp t ≤ 1+2^b*ε := by linarith only [ht,hu,hsum]
  rw [framePrice,le_div_iff₀ (Real.log_pos (by norm_num))]
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (exp_pos t) hj)).mpr hj

theorem separate_frames (p : W → ℝ) (q z : I → W → ℝ) (Y : I → W → ℕ) (b : I → ℕ)
    {ε : ℝ} (hp : ∀ w, 0 ≤ p w) (hm : (∑ w, p w) ≤ 1)
    (dom : ∀ i w, p w ≤ 2^(b i)*q i w)
    (sep : ∀ i w, ((2:ℝ)^(Y i w)-1)*q i w ≤ z i w)
    (safe : ∀ i, (∑ w, z i w) ≤ ε) :
    (∑ w, p w * (∑ i, (Y i w:ℝ))) ≤ ∑ i, framePrice (b i) ε := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => weighted_frame p (Y i) hp hm
    (replacement_moment p (q i) (z i) (Y i) (dom i) (sep i) (safe i))

theorem equal_frames (p : W → ℝ) (q z : I → W → ℝ) (Y : I → W → ℕ)
    {B N : ℕ} (hB : 0 < B) (hN : 0 < N) (fits : Fintype.card I * B ≤ N)
    {ε : ℝ} (hε : 0 ≤ ε) (hp : ∀ w, 0 ≤ p w) (hm : (∑ w, p w) ≤ 1)
    (dom : ∀ i w, p w ≤ 2^B*q i w)
    (sep : ∀ i w, ((2:ℝ)^(Y i w)-1)*q i w ≤ z i w)
    (safe : ∀ i, (∑ w, z i w) ≤ ε) :
    (∑ w, p w * (∑ i, (Y i w:ℝ))) / N ≤ frameRate B ε := by
  have he := separate_frames p q z Y (fun _ => B) hp hm dom sep safe
  rw [sum_const,nsmul_eq_mul,card_univ] at he
  refine le_trans (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)) ?_
  have hf : (Fintype.card I:ℝ) * B ≤ N := by exact_mod_cast fits
  have hn : 0 ≤ framePrice B ε := div_nonneg
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    (Real.log_pos (by norm_num)).le
  rw [frameRate,div_le_div_iff₀ (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hB)]
  linarith only [mul_le_mul_of_nonneg_right hf hn]

/-- Once the weighted rate reaches one half, the finite bound forces
a quantitative logarithmic gap. A constant is absorbed using N ≥ 5. -/
theorem logarithmic_gap {N B : ℕ} (hn : 5 ≤ N) (hb : 0 < B) {r : ℝ}
    (hr : 1/2 ≤ r) (hu : r ≤ frameRate B (1/(N:ℝ)^2)) :
    log (N:ℝ)/B ≤ log 2*(1-r) := by
  have hn' : (5:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hb' : (1:ℝ) ≤ B := Nat.one_le_cast.mpr hb
  have hb0 : (0:ℝ) < B := by positivity
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have h2 : 1/2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [one_div,Real.log_inv] at h
    linarith only [h]
  rw [frameRate,framePrice,le_div_iff₀ hb0,le_div_iff₀ hl] at hu
  let x := (2:ℝ)^B*(1/(N:ℝ)^2)
  have hp : 0 < x := by unfold x; positivity
  have hx : 1/4 ≤ x := by
    have h1 : 1/2 ≤ r*B := hr.trans (le_mul_of_one_le_right (by linarith) hb')
    have h3 : (1:ℝ)/2*(1/2) ≤ r*B*log 2 :=
      mul_le_mul h1 h2 (by norm_num) (by linarith only [h1])
    change r*B*log 2 ≤ log (1+x) at hu
    linarith only [h3,hu,Real.log_le_sub_one_of_pos (by positivity : 0 < 1+x)]
  have he := Real.log_le_log (show 0 < 1+x by positivity)
    (show 1+x ≤ 5*x by linarith only [hx])
  rw [Real.log_mul (by norm_num) hp.ne'] at he
  have he' : log x = (B:ℝ)*log 2 - 2*log N := by
    unfold x
    rw [Real.log_mul (by positivity) (by positivity),one_div,Real.log_inv,Real.log_pow,Real.log_pow]
    norm_num
    ring
  rw [he'] at he
  change r*B*log 2 ≤ log (1+x) at hu
  rw [div_le_iff₀ hb0]
  linarith only [hu,he,Real.log_le_log (by norm_num : (0:ℝ) < 5) hn']

/-- At risk N⁻², any rate approaching one from below requires frame
lengths growing strictly faster than log N. -/
theorem superlog_necessary (B : ℕ → ℕ) (g : ℕ → ℝ) (hb : ∀ N, 0 < B N)
    (hprice : ∀ᶠ N : ℕ in atTop, g N ≤ frameRate (B N) (1/(N:ℝ)^2))
    (hfull : ∀ r < (1:ℝ), ∀ᶠ N : ℕ in atTop, r ≤ g N) :
    Tendsto (fun N : ℕ => log (N:ℝ)/B N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (B N:ℝ)/log N) atTop atTop := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have h0 : Tendsto (fun N : ℕ => log (N:ℝ)/B N) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
      exact ha.trans_le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (Nat.cast_nonneg _))
    intro b h
    let r := 1 - b/log 2
    have hr : r < 1 := sub_lt_self _ (div_pos h hl)
    filter_upwards [eventually_ge_atTop (5:ℕ),hprice,hfull (1/2) (by norm_num),
      hfull ((1+r)/2) (by linarith only [hr])] with N hn hu hg hg'
    refine lt_of_le_of_lt (logarithmic_gap hn (hb N) hg hu) ?_
    have hh : r < g N := by linarith only [hr,hg']
    unfold r at hh
    field_simp at hh
    linarith only [hh]
  refine ⟨h0,tendsto_atTop.2 ?_⟩
  intro b
  let k := max b 1
  have hk : 0 < k := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [h0.eventually (eventually_lt_nhds (one_div_pos.mpr hk)),
    eventually_gt_atTop (1:ℕ)] with N h hn
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
  have ht := Real.log_pos hn'
  have hb' := Nat.cast_pos (α := ℝ) |>.mpr (hb N)
  refine le_trans (le_max_left b 1) ?_
  change k ≤ (B N:ℝ)/log N
  rw [le_div_iff₀ ht]
  rw [div_lt_div_iff₀ hb' hk] at h
  linarith only [h]

/-- A probabilistic unit-rate guarantee for the joint all-pass event
supplies the weighted-rate premise in superlog_necessary. -/
theorem full_from_joint {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (p : ∀ N, Ω N → ℝ) (Y : ∀ N, Ω N → ℕ) (hp : ∀ N w, 0 ≤ p N w)
    (full : ∀ t : ℝ, 0 < t → t < 1 → Tendsto
      (fun N : ℕ => ∑ w, if (N:ℝ)*t ≤ Y N w then p N w else 0) atTop (𝓝 1))
    (r : ℝ) (hr : r < 1) :
    ∀ᶠ N : ℕ in atTop, r ≤ (∑ w, p N w * Y N w)/(N:ℝ) := by
  let t := (1+max r 0)/2
  have ht : 0 < t := by unfold t; linarith only [le_max_right r 0]
  have ht' : t < 1 := by
    unfold t
    linarith only [max_lt hr (show (0:ℝ)<1 by norm_num)]
  have hr' : r < t := by unfold t; linarith only [hr,le_max_left r 0]
  have h := (full t ht ht').const_mul t
  rw [mul_one] at h
  filter_upwards [h.eventually (eventually_gt_nhds hr'),eventually_gt_atTop (0:ℕ)]
    with N he hn
  refine le_trans he.le ?_
  rw [le_div_iff₀' (Nat.cast_pos.mpr hn),Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro w _
  split
  next hw => linarith only [mul_le_mul_of_nonneg_left hw (hp N w)]
  next =>
    rw [mul_zero,mul_zero]
    exact mul_nonneg (hp N w) (Nat.cast_nonneg _)

/-- Before the asymptotic schedule grows, the sole reserved experimental
expert is chosen with certainty. In particular B₀=N=1024 is a one-frame
experiment and pays only the final verification charge. -/
theorem cold_start {S : Type*} {M : Task S} (P : Portfolio M) {B₀ N : ℕ}
    (hf : P.clock = squareRoot B₀) (hn : 0 < N) (hs : N ≤ B₀) :
    (P.design N).B = N ∧ (P.design N).m = 1 ∧ (P.design N).J = 1 ∧
      P.ceiling N 0 = min (P.extra N 0) N ∧
      ∀ p j, (P.design N).prob p j = 1 := by
  have hb : P.clock.B N = N := by
    rw [hf]
    change size B₀ N = N
    rw [size,max_eq_right (show 1 ≤ N from hn)]
    exact min_eq_left (hs.trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hm : P.clock.m N = 1 := by rw [P.clock.m_eq hn,hb,Nat.div_self hn]
  have hl := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hj : breadth (P.clock.m N) = 1 := by
    rw [hm,breadth,Nat.cast_one,one_add_one_eq_two,div_self hl]
    simp
  have hg : explore (P.clock.m N) = 1 := by simp [hm,explore,denom,root4]
  refine ⟨hb,hm,hj,?_,?_⟩
  · simp [Portfolio.ceiling,hb,hj]
  · intro p j
    change (1-explore (P.clock.m N))*p j +
      explore (P.clock.m N)/breadth (P.clock.m N) = 1
    simp [hg,hj]

end Delivery
end UniversalDistillation
