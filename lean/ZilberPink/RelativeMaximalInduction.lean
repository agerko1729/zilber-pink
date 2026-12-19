import ZilberPink.RelativeMaximalSlices
import ZilberPink.PeriodSliceInduction
import ZilberPink.AffineZilberPink

/-!
# Finiteness for one variation from point drops in immersive subvarieties
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

variable {V} (h : V.RelativePointTest)
include h

theorem RelativePointTest.smaller (n : ℕ) : V.OrbitOnSmaller n := by
  induction n with
  | zero =>
    intro B _ _ _ hd _
    have hn : 0 ≤ sdim (whole B.X) := Int.natCast_nonneg _
    omega
  | succ n ih =>
    intro B f hf hi hd he
    obtain ⟨_,⟨G⟩⟩ := B.M.exists_coverProjection
    let P := G.sourcePiece
    let hg := hf.comp P.regular
    let W := V.pullback hg
    have hg' := hi.comp P.embedding.injective
    have hp : W.data.p (whole P.B.X) = sdim (whole P.B.X) :=
      (G.source_period (V.pullback hf)).trans (he.trans G.source_dimension.symm)
    have hd' : sdim (whole P.B.X) ≤ n := by
      have ht : sdim (whole P.B.X) = sdim (whole B.X) := G.source_dimension
      omega
    have hj : ∀ x : P.B.X, P.B.M.rep x G.j ≠ 0 := fun x => G.coord_ne x.val x.property
    have hk := W.orbitBound_of_maximalChart hj hp (ih.slices hg hg' hd') (h.nondense hg hg' hp)
    exact openOrbitBound_of_piece P (hk.nondense hp)

theorem RelativePointTest.finiteOptima : V.FiniteOptima := by
  apply V.finiteOptima_iff_nondense_slices.mpr
  intro B f hf hi _ he
  exact (h.smaller ((sdim (whole B.X)).toNat + 1) B f hf hi (by omega) he).nondense he

end Variation
end
end ZilberPink.Coordinates
