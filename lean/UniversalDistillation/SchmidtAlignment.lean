module

public import UniversalDistillation.StoppedApplications
public import UniversalDistillation.Kraus

/-!
# The aligned-target bound before a virtual release test

The Schmidt ranks can be arbitrary positive integers. The residual
memory is expressed in aligned Schmidt bases on the success branch.
All rank decompositions are on pre-test states. No monotonicity of rank
under a nonlocal virtual Bell projection is needed.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Stops
open Finset Real Filter Online
open scoped Topology

open Phase

/-- A finite decomposition of the overlap on a rank-D maximally
entangled target. The input branch has at most R Schmidt terms per
pure component. Its norm may include unused spectator coordinates. -/
structure RankTest (D R : ℕ) (good mass : ℝ) where
  leaves : ℕ
  left : Fin leaves → Fin R → Fin D → ℂ
  right : Fin leaves → Fin R → Fin D → ℂ
  overlap : good = (∑ i, ‖∑ t, ∑ j, left i t j * right i t j‖^2)/D
  amount : (∑ i, ∑ t, (∑ j, ‖left i t j‖^2)*(∑ j, ‖right i t j‖^2)) ≤ mass

theorem RankTest.bound {D R : ℕ} {good mass : ℝ} (T : RankTest D R good mass)
    (hd : 0 < D) : good * D ≤ R * mass := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hd
  have h := mul_le_mul_of_nonneg_left T.amount (Nat.cast_nonneg (α := ℝ) R)
  rw [Finset.mul_sum] at h
  rw [(eq_div_iff hp.ne').mp T.overlap]
  refine le_trans (sum_le_sum ?_) h
  intro i _
  let v := fun t => ∑ j, T.left i t j * T.right i t j
  have hh : ‖∑ t, v t‖^2 ≤ R*(∑ t, ‖v t‖^2) := by
    simpa using product_overlap (fun _ => 1) v
  exact hh.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun t _ => product_overlap (T.left i t) (T.right i t))) (Nat.cast_nonneg _))

def joint {D r : ℕ} (X : Fin D → Fin D → Fin r → Fin r → ℂ) :=
  ‖∑ j, ∑ i, X i i j j‖^2 / (D*(r:ℝ))

/-- Diagonal amplitudes on the outgoing memory after contracting the D
released coordinates. The square root of v is the branch amplitude. -/
theorem joint_identity {D r : ℕ} {v : ℝ} (hd : 0 < D) (hr : 0 < r) (hv : 0 ≤ v)
    (X : Fin D → Fin D → Fin r → Fin r → ℂ) (a : Fin r → ℝ)
    (aligned : ∀ j, (∑ i, X i i j j) = ((√(v*D)*a j:ℝ):ℂ)) :
    joint X * (D*(r:ℝ)) = v*D*(∑ j, a j)^2 := by
  have hD := Nat.cast_pos (α := ℝ) |>.mpr hd
  have hr' := Nat.cast_pos (α := ℝ) |>.mpr hr
  simp only [joint,aligned,← Complex.ofReal_sum,← Finset.mul_sum,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,div_mul_cancel₀ _ (mul_pos hD hr').ne']
  rw [mul_pow,Real.sq_sqrt (by positivity)]

def logDimension (D : ℕ) := log (D:ℝ)/log 2
def halfEntropy {r : ℕ} (a : Fin r → ℝ) := 2*log (∑ j, a j)/log 2

theorem spectral_factor {D R r l : ℕ} (hd : 0 < D) (hR : 0 < R)
    (a : Fin r → ℝ) (ha : 0 < ∑ j, a j) :
    exp (-((l:ℝ)+logDimension R-halfEntropy a-logDimension D)*log 2) =
      D*(∑ j, a j)^2 / (R*(2:ℝ)^l) := by
  have hD := Nat.cast_pos (α := ℝ) |>.mpr hd
  have hr := Nat.cast_pos (α := ℝ) |>.mpr hR
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he : (0:ℝ) < D*(∑ j, a j)^2/(R*2^l) := by positivity
  rw [← Real.exp_log he,Real.exp_injective.eq_iff,Real.log_div (by positivity) (by positivity),
    Real.log_mul hD.ne' (by positivity),Real.log_mul hr.ne' (by positivity),Real.log_pow,
    Real.log_pow,logDimension,halfEntropy,logDimension]
  push_cast
  field_simp
  ring

/-- The comparison is valid with any prior auxiliary memory spectrum.
Input u is the nominal pre-test weight. q and f are the replacement
pre-test and failure weights at the same stopped outcome. -/
theorem branch_comparison {D R r l : ℕ} {u v q f z : ℝ}
    (hd : 0 < D) (hR : 0 < R) (hr : 0 < r) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (X : Fin D → Fin D → Fin r → Fin r → ℂ) (a : Fin r → ℝ)
    (ha : 0 < ∑ j, a j) (aligned : ∀ j, (∑ i, X i i j j) = ((√(v*D)*a j:ℝ):ℂ))
    (nominal : RankTest (D*r) (R*2^l) (joint X) u)
    (alternative : RankTest (D*r) R z q)
    (dom : joint X ≤ 2^l*z)
    (release : RankTest D R (q-f) q) :
    let ratio := v*exp (-((l:ℝ)+logDimension R-halfEntropy a-logDimension D)*log 2)
    ratio ≤ u ∧ ratio ≤ q ∧ (2*R ≤ D → ratio ≤ 2*f) := by
  have h1 := nominal.bound (Nat.mul_pos hd hr)
  have h2 := alternative.bound (Nat.mul_pos hd hr)
  push_cast at h1 h2
  have he := joint_identity hd hr hv X a aligned
  rw [he] at h1
  have hD := Nat.cast_pos (α := ℝ) |>.mpr hd
  have hR' := Nat.cast_pos (α := ℝ) |>.mpr hR
  have hr' := Nat.cast_pos (α := ℝ) |>.mpr hr
  have h3 := mul_le_mul_of_nonneg_right dom (mul_pos hD hr').le
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2:ℝ)^l by positivity)
  dsimp only
  rw [spectral_factor hd hR a ha,← mul_div_assoc]
  have hz : v*(D*(∑ j, a j)^2)/(R*2^l) ≤ q := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,h3,h4]
  refine ⟨?_,hz,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h1]
  · intro h
    refine hz.trans ?_
    apply (mul_le_mul_iff_left₀ hD).mp
    have h5 : 2*(R:ℝ) ≤ D := by exact_mod_cast h
    linarith only [release.bound hd,mul_le_mul_of_nonneg_right h5 hq]

end Stops
end UniversalDistillation
