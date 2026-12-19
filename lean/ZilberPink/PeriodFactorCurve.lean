import ZilberPink.PeriodFactorCover
import ZilberPink.PeriodFactorPullback
import ZilberPink.EqualPeriodCurve

/-!
# A curve comparison after a finite covering of a dense open

The curve may be any of the smooth auxiliary curves surjecting
on the fundamental group. Take the quotient by actual monodromy
so that the reference isometry comes from an ambient path.
-/

namespace ZilberPink.Coordinates.Variation

open Set ProjectiveModel

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X) (C : A.M.SurjectiveCurve)

/-- A component of the equal-period relation and a finite
topological covering on an algebraic open of the base. -/
structure PeriodCurveFactor where
  Y : Subvariety (A.product C.C).X
  component : Y ∈ maximalMembers (inside (V.curveCorrespondence (x := z) le_rfl C))
  projection : CommonProjectionOpen A C.C Y
  finite : ∀ t, (projection.toBase ⁻¹' {t}).Finite
  dense : DenseRange projection.right
  t : projection.sourcePiece.B.X
  path : Path (A.M.point (projection.left t)) (A.M.point (C.f (projection.right t)))
  maximal : V.dimPointLie (projection.left t) = V.data.g (whole A.X)
  identification : (V.pullback projection.regular_left).PathIdentification
    (V.pullback (C.regular.comp projection.regular_right)) t (V.transportChange path)

theorem exists_periodCurveFactor (hp : V.data.p (whole A.X) = 1) : Nonempty (V.PeriodCurveFactor z C) := by
  have hl := V.monodromy_domainLevel A.smooth z
  obtain ⟨Y,hY,h₁,h₂⟩ := V.exists_dominant_period_curve A.smooth le_rfl hl hp C
  obtain ⟨b,hb⟩ := V.bound_curveCorrespondence A.smooth le_rfl hl hp C
  have hf (x : A.X) : ((Y : Set (A.M.Product C.C.M)) ∩ Product.fst ⁻¹' {x}).Finite :=
    (hb x).1.subset (inter_subset_inter_left _ hY.1)
  obtain ⟨P⟩ := A.exists_commonProjectionOpen C.C Y h₁ hf
  have hd : DenseRange P.left := by rw [DenseRange,P.range_left]; exact P.isOpen.dense P.nonempty
  obtain ⟨t,γ,hm,he⟩ := V.identification_of_period_eq P.regular_left (C.regular.comp P.regular_right)
    A.smooth P.sourcePiece.B.smooth hd z (fun x => hY.1 x.property.2)
  exact ⟨⟨Y,hY,P,P.finite_toBase hf,P.dense_right h₂,t,γ,hm,he⟩⟩

theorem exists_curve_factor (hp : V.data.p (whole A.X) = 1) :
    ∃ C : A.M.SurjectiveCurve, Nonempty (V.PeriodCurveFactor z C) := by
  obtain ⟨C⟩ := A.M.exists_surjective_curve A.smooth
  exact ⟨C,V.exists_periodCurveFactor z C hp⟩

namespace PeriodCurveFactor

variable {V z C} (D : V.PeriodCurveFactor z C)

theorem period_eq (x : D.projection.sourcePiece.B.X) :
    V.chosenPeriodMap (z := z) le_rfl (D.projection.left x) =
      V.chosenPeriodMap le_rfl (C.f (D.projection.right x)) := D.component.1 x.property.2

theorem local_quotients :
    (V.pullback D.projection.regular_left).LocalHodgeQuotient ((V.pullback C.regular).pullback D.projection.regular_right) ∧
      ((V.pullback C.regular).pullback D.projection.regular_right).LocalHodgeQuotient (V.pullback D.projection.regular_left) :=
  ⟨D.identification.quotient D.projection.sourcePiece.B.smooth,D.identification.reverse.quotient D.projection.sourcePiece.B.smooth⟩

end PeriodCurveFactor
end ZilberPink.Coordinates.Variation
