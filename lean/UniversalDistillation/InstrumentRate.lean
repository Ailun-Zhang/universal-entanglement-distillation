module

public import UniversalDistillation.Kernels
public import UniversalDistillation.SeparablePorts

/-!
# One policy across all finite quantum response trees

Two different trees can have unrelated hidden states and different
numbers of leaves. Their policies agree after the same visible record.
The proof constructs the calibrated experiment from these kernels.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UniversalDistillation
namespace Delivery
open Finset Real Filter Online
open scoped Topology

variable {D : Design} {T U : Tree D}

/-- All dependence of the controller on a quantum instrument is through
its previous arm labels and reported lengths. In particular no latent
Bell label can enter its state. -/
theorem observation_invariance (T U : Tree D) (w : Fin T.n) (v : Fin U.n) (t : ℕ)
    (ht : t ≤ D.m)
    (h : ∀ s < t, T.execute.chosen s w = U.execute.chosen s v ∧
      T.execute.paid s w = U.execute.paid s v) :
    T.pred t (T.history t w) = U.pred t (U.history t v) := by
  suffices hc : T.capital t (T.history t w) = U.capital t (U.history t v) by
    funext j
    simp only [Tree.pred,hc]
  induction t with
  | zero => funext j; rw [Tree.capital,Tree.capital]
  | succ t ih =>
    have hh := ih (by omega) (fun s hs => h s (by omega))
    have hs := h t (by omega)
    change T.arm t (T.history (t+1) w) = U.arm t (U.history (t+1) v) ∧
      T.received t (T.history (t+1) w) = U.received t (U.history (t+1) v) at hs
    funext j
    rw [Tree.capital,Tree.capital,← T.history_step ht,← U.history_step ht,hh,hs.1,hs.2]

/-- A frame error flag is observed in the ideal output test. Its
unconditional distribution at the child level is obtained by either
verification scheme. -/
structure Readout (T : Tree D) (s : ℕ) where
  wrong : ℕ → Fin T.n → Bool
  fresh : ∀ t, t < D.m →
    (∃ C : Check s, (∑ v, if wrong t v then T.mass (t+1) v else 0) = C.risk) ∨
    (∃ C : Pivot.Verification s,
      (∑ v, if wrong t v then T.mass (t+1) v else 0) = C.risk)

def Readout.onLeaves {s : ℕ} (V : Readout T s) : Verified T.execute s where
  wrong t w := V.wrong t (T.history (t+1) w)
  fresh t ht := by
    have h := T.history_law ht (fun i => if V.wrong t i then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rcases V.fresh t ht with ⟨C,hc⟩ | ⟨C,hc⟩
    · exact Or.inl ⟨C,h.trans hc⟩
    · exact Or.inr ⟨C,h.trans hc⟩

variable {S : Type*} {M : Task S}

/-- A finite description of each response. The first field specifies
the physical kernels conditional on a chosen action. It can contain
arbitrarily many adaptive rounds within a frame. -/
structure Laboratory (P : Portfolio M) (x : S) where
  tree : ∀ N, Tree (P.design N)
  labels : PortLaws P x tree Partition ∨ PortLaws P x tree Autonomous
  finalCheck : ∀ N, Readout (tree N) (P.clock.s N)
  crop : ∀ N, 0 < N → CanCrop M x N (finalCheck N).onLeaves

def Laboratory.experiment {P : Portfolio M} {x : S} (L : Laboratory P x) :
    Experiment P x where
  paths N := (L.tree N).execute
  verified N := (L.finalCheck N).onLeaves
  crop := L.crop
  windows := by
    rcases L.labels with h | h
    · exact stationary_windows (from_kernels h)
    · exact autonomous_windows (from_kernels h)

/-- One source-independent controller, with the rate measured against
the entire admissible fixed-length class. The requirement on the
laboratory is finite operational closure for the prescribed menus. -/
theorem online_from_instruments (M : Task S)
    [TopologicalSpace S] [SecondCountableTopology S]
    (hc : ∀ n k (c : M.Code n k), Continuous (M.err c))
    (F : Schedule) (extra : ℕ → ℕ → ℕ)
    (lab : ∀ P : Portfolio M, ∀ x, Laboratory P x) :
    ∃ P : Portfolio M, P.clock = F ∧ P.extra = extra ∧ Covers P.menu ∧
      ∀ x, (∀ N, 0 < N → ((lab P x).experiment.verified N).risk ≤ 1/(N:ℝ)^2) ∧
        pLiminf P (lab P x).experiment.paths = M.capacity x := by
  obtain ⟨P,hF,he,hm,h⟩ := universal M hc F extra
  exact ⟨P,hF,he,hm,fun x => h x (lab P x).experiment⟩

end Delivery
end UniversalDistillation
