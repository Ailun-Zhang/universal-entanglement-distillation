module

public import UniversalDistillation.TreeExecution
public import UniversalDistillation.StationaryWindows

/-!
# Generating expert moments from instruments

A kernel describes one action at one depth. A history and latent Bell
pattern determine a distribution over children for each fresh hash seed.
The only exact-delivery condition concerns a correctable word with no
false candidate. We derive the deficit identity by summing these kernels.
All sums are finite, including the exceptional histories of mass zero.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

open Hashing

variable {S : Type*} {M : Task S} {D : Design}

structure Kernel (T : Tree D) (E : Expert M) (s t : ℕ) (j : Fin D.J) where
  p : Fin T.n → Pattern (E.tiles D.B) E.pairs → ℝ
  conditional : Fin T.n → Pattern (E.tiles D.B) E.pairs →
    Shuffle (E.tiles D.B*E.pairs) → Fin T.n → ℝ
  nonnegative : ∀ i x, 0 ≤ p i x
  history : ∀ i, (∑ x, p i x) = T.mass t i
  positive : ∀ i x U v, 0 ≤ conditional i x U v
  normalized : ∀ i x U, (∑ v, conditional i x U v) = 1
  marginal : ∀ i v, T.mass t i * (if T.parent t v = i ∧ T.arm t v = j then
      T.row t v else 0) = ∑ x, p i x * ((∑ U, conditional i x U v) /
        Fintype.card (Shuffle (E.tiles D.B*E.pairs)))
  clean : ∀ i x U v, 0 < E.capacity D.B s → badCount x ≤ E.cutoff D.B →
    ¬ conflict (E.cutoff D.B) (E.hash D.B s) x U → conditional i x U v ≠ 0 →
    (T.received t v:ℝ)/D.B = E.perSite D.B s

variable {T : Tree D} {E : Expert M} {s t : ℕ} {j : Fin D.J}
  (K : Kernel T E s t j)

def Kernel.loss (_ : Kernel T E s t j) (v : Fin T.n) := E.perSite D.B s - (T.received t v:ℝ)/D.B

def Kernel.frame (ht : t < D.m) : Frame E D.B s T.n where
  p := K.p
  z i x U := ∑ v, K.conditional i x U v * K.loss v
  nonneg := K.nonnegative
  total := by simp only [K.history,T.mass_one t ht.le]
  bound i x U := by
    have he : (∑ v, K.conditional i x U v*E.perSite D.B s) = E.perSite D.B s := by
      rw [← sum_mul,K.normalized,one_mul]
    exact le_trans (sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity : 0 ≤ (T.received t v:ℝ)/D.B)) (K.positive i x U v))) he.le
  correct i x U hcap hx hu := by
    apply sum_eq_zero
    intro v _
    by_cases h : K.conditional i x U v = 0
    · rw [h,zero_mul]
    · rw [Kernel.loss,K.clean i x U v hcap hx hu h,sub_self,mul_zero]

theorem Kernel.moment_identity (ht : t < D.m) (hr : D.rate j = E.perSite D.B s)
    (i : Fin T.n) : T.execute.gap t i j = (K.frame ht).meanGap i := by
  change T.mass t i * T.moment t i j (fun v => D.rate j-(T.received t v:ℝ)/D.B) = _
  rw [hr,Tree.moment,Finset.mul_sum]
  let a := Fintype.card (Shuffle (E.tiles D.B*E.pairs))
  calc
    _ = ∑ v, (∑ x, K.p i x * ((∑ U, K.conditional i x U v) / a)) * K.loss v := by
      apply sum_congr rfl
      intro v _
      rw [← mul_assoc,K.marginal]
      rfl
    _ = ∑ v, ∑ x, K.p i x * ((∑ U, K.conditional i x U v*K.loss v) / a) := by
      apply sum_congr rfl
      intro v _
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro x _
      rw [← Finset.sum_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul,sum_comm]
      rfl

variable {P : Portfolio M}

/-- A physical code tree can be supplied in terms of its response rows
and a local dilation at each commissioned expert. Its policy and full
probability law are then fixed by Tree.execute. -/
def PortLaws (P : Portfolio M) (x : S) (tree : ∀ N, Tree (P.design N))
    (Law : ∀ n : ℕ, (Fin n → ℝ) → ℝ → Type 1) : Prop :=
  ∀ (N j : ℕ) (ha : P.active N j), ∀ t (ht : t < (P.design N).m),
    ∃ K : Kernel (tree N) (P.menu j) (P.clock.s N) t (P.slot ha),
      ∀ d, Nonempty (Law (tree N).n ((K.frame ht).piece d) ((P.menu j).error x))

theorem from_kernels {x : S} {tree : ∀ N, Tree (P.design N)}
    {Law : ∀ n : ℕ, (Fin n → ℝ) → ℝ → Type 1}
    (hl : PortLaws P x tree Law) :
    LocalExperiments P x (fun N => (tree N).execute) Law := by
  intro N j ha t ht
  obtain ⟨K,hK⟩ := hl N j ha t ht
  exact ⟨K.frame ht,K.moment_identity ht (P.slot_rate ha),hK⟩

end Delivery
end UniversalDistillation
