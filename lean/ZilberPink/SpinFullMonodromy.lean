import ZilberPink.SpinFullSkew
import ZilberPink.MKAdjoint
import ZilberPink.NFMonodromy
import ZilberPink.MOFull

/-!
# The full monodromy Lie algebra in moving rank three

The moving adjoint has weight zero and rank equal to the monodromy
dimension. In rank at most two the exponent of the circle acts with
commutator rank zero on the Hodge Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix Module
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem pointOrbitRank_zero_small_weight_zero (V : Variation M r) (hw : V.weight = 0)
    (hr : r ≤ 2) (x : X) : V.pointOrbitRank x = 0 := by
  have hB := V.polarized x x (V.covers x)
  let hG := rational_pointGroup V.weight V.label _ hB.basis
  have hl : finrank ℂ (V.pointLieSpace x) ≤ 1 := by
    refine (SpinFull.finrank_skew _ hB.form_unit (SpinFull.form_symm hB hw) _ ?_).trans (SpinFull.card_two hr)
    intro T hT
    exact lie_formIsometries (lieSpace_mono hG (rational_formIsometries _) (hB.pointGroup_le_isometries hw) hT)
  let f := GradeProjection.bracket (grade V.weight V.label (V.H x x))
  have hu : finrank ℂ ((V.pointLieSpace x).map f) ≤ 1 := (Submodule.finrank_map_le _ _).trans hl
  have he : (finrank ℂ ((V.pointLieSpace x).map f) : ℤ) = 2 * V.pointOrbitRank x :=
    grading_orbit_rank hG hB (torus_le_pointGroup _ _ _)
  omega

variable [IrreducibleSpace X]

theorem monodromyDimension_ge_three (V : Variation M r) (hs : M.Smooth)
    {Y : Subvariety X} (hp : 0 < V.data.p Y) (z : X) : 3 ≤ V.monodromyDimension z := by
  by_contra! hn
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth hs z
  have hr : D.s ≤ 2 := by rw [D.rank_eq]; omega
  obtain ⟨y,_,hy⟩ := (D.moving.variation.domain_isGreatest Y).1
  have h := D.period_le_moving Y
  rw [←hy,D.moving.variation.pointOrbitRank_zero_small_weight_zero rfl hr y] at h
  exact hp.not_ge h

theorem genericLie_finrank_le_three (V : Variation M 3) (hs : M.Smooth) (hw : V.weight = 0)
    (z : X) : finrank ℂ (lieSpace (V.rational_genericGroup hs z)) ≤ 3 := by
  have hB := V.polarized z z (V.covers z)
  exact (SpinFull.finrank_skew _ hB.form_unit (SpinFull.form_symm hB hw) _
    (fun _ ht => V.genericLie_skew z hw ht)).trans_eq SpinFull.card_three

theorem monodromyDimension_three (V : Variation M 3) (hs : M.Smooth) (hw : V.weight = 0)
    {Y : Subvariety X} (hp : 0 < V.data.p Y) (z : X) : V.monodromyDimension z = 3 :=
  le_antisymm ((Submodule.finrank_mono (V.lie_algebraicMonodromy_le hs z)).trans
    (V.genericLie_finrank_le_three hs hw z)) (V.monodromyDimension_ge_three hs hp z)

theorem fullMonodromyLie_three (V : Variation M 3) (hs : M.Smooth) (hw : V.weight = 0)
    {Y : Subvariety X} (hp : 0 < V.data.p Y) (z : X) : V.FullMonodromyLie hs z :=
  Submodule.eq_of_le_of_finrank_le (V.lie_algebraicMonodromy_le hs z)
    ((V.genericLie_finrank_le_three hs hw z).trans (V.monodromyDimension_ge_three hs hp z))

end
end ZilberPink.Coordinates.Variation
