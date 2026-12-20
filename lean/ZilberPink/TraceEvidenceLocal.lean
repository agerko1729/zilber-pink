import ZilberPink.TraceEvidencePullback
import ZilberPink.TraceEvidenceCriterion

/-!
# Assembly of local arithmetic presentations on a finite network

The individual branches need only agree at the vertices up to
permutation. There is no growth hypothesis or family of polarizations.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Net

variable {x : punctured P} (N : Net P A x)

variable {d s : ℕ} {D : Form d s}

structure Presentation (D : Form d s) where
  m : ℕ
  pos : 0 < m
  value : N.Vertex → Fin m → Data d r s
  perm : N.Edge → Equiv.Perm (Fin m)
  branch : N.Edge → Fin m → ℂ → Data d r s
  start : ∀ e i, branch e i (N.loc (N.source e)) = value (N.source e) i
  finish : ∀ e i, branch e i (N.loc (N.target e)) = value (N.target e) (perm e i)
  z : ∀ e i t, t ∈ Icc (0:ℝ) 1 → ∀ k, AlgebraicGerm (fun u => (branch e i u).z k) (N.segment e t)
  K : ∀ e i t, t ∈ Icc (0:ℝ) 1 → ∀ k l, AlgebraicGerm (fun u => (branch e i u).K k l) (N.segment e t)
  horizontal : ∀ e i t, t ∈ Icc (0:ℝ) 1 → ∀ᶠ u in 𝓝 (N.segment e t), Data.Restricts D A (branch e i) u

variable {N}

theorem Presentation.passes (H : N.Presentation D) (ha : AnalyticOnNhd ℂ A (punctured P)) : N.Passes := by
  intro δ
  let T : N.Samples := ⟨H.m,H.pos,fun v i => Data.value D δ A (N.loc v) (H.value v i),H.perm⟩
  apply N.smallErrors_of_edgeSolutions T
  intro e i
  refine ⟨fun u => Data.value D δ A u (H.branch e i u),fun t ht => ?_,?_,?_⟩
  · exact Data.solves δ (ha _ (N.segment_avoids e t ht)).differentiableAt (H.horizontal e i t ht)
      (H.z e i t ht) (H.K e i t ht)
  · exact congrArg _ (H.start e i)
  exact congrArg _ (H.finish e i)

end Net
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
