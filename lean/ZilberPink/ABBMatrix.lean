import ZilberPink.ZOResidue
import ZilberPink.ZLRows

/-!
# Matrix ranks at representatives of the same affine prime

Each fixed minor is low. Its eventual vanishing is equivalent
to its eventual membership in the common prime.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates Separation MvPolynomial

variable {n b : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n}
    (N : MaximalSystem L u x) (G : MaximalSystem L u y) (hu : Tendsto u (L : Filter ℕ) atTop)
    (he : N.prime =ᶠ[(L : Filter ℕ)] G.prime) {A : ℕ → Matrix (Fin b) (Fin n) (JetRing n)}

include hu he

private theorem rank_le (hA : LowMatrix L u A) :
    ∀ᶠ a in (L : Filter ℕ), (systemAt A x a).rank ≤ (systemAt A y a).rank := by
  obtain ⟨k,_,s,t,hr⟩ := MinorCorrection.eventually_fullRank_minor L (systemAt A x)
  let p := fun a => ((A a).submatrix s t).det
  have hp := (hA.submatrix (fun _ => s) (fun _ => t)).det hu
  have hv (a) (z : ℕ → Vec n) : eval (z a) (p a) = ((systemAt A z a).submatrix s t).det :=
    (eval (z a)).map_det _
  have hn : ∀ᶠ a in (L : Filter ℕ), eval (y a) (p a) ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro hz
    have hh := (G.low_iff hu hp).mpr hz
    obtain ⟨a,hr,he,hh⟩ := (hr.and (he.and hh)).exists
    apply hr.2
    rw [← hv]
    apply (N.chart a).center_mem
    change p a ∈ (N.prime a).asIdeal
    rwa [he]
  filter_upwards [hr,hn] with a hr hn
  rw [hv] at hn
  rw [hr.1]
  have hh : ((systemAt A y a).submatrix s t).rank = k := by
    simpa using (Matrix.linearIndependent_rows_of_det_ne_zero hn).rank_matrix
  exact hh.ge.trans ((systemAt A y a).rank_submatrix_le s t)

theorem rank_matrix_eq (hA : LowMatrix L u A) :
    ∀ᶠ a in (L : Filter ℕ), (systemAt A x a).rank = (systemAt A y a).rank := by
  filter_upwards [N.rank_le G hu he hA,G.rank_le N hu he.symm hA] with a h h'
  exact le_antisymm h h'

theorem finrank_kernel_eq (hA : LowMatrix L u A) :
    ∀ᶠ a in (L : Filter ℕ), Module.finrank ℂ (systemAt A x a).mulVecLin.ker =
      Module.finrank ℂ (systemAt A y a).mulVecLin.ker := by
  filter_upwards [N.rank_matrix_eq G hu he hA] with a h
  have h₁ := (systemAt A x a).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (systemAt A y a).mulVecLin.finrank_range_add_finrank_ker
  change Module.finrank ℂ (systemAt A x a).mulVecLin.range =
    Module.finrank ℂ (systemAt A y a).mulVecLin.range at h
  omega

end ZilberPink.Precision.Locus.MaximalSystem
