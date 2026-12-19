import ZilberPink.CurveJetFiniteness
import ZilberPink.CurveJetNecessity
import ZilberPink.ADFFiniteness

/-!
# Equivalent conditions on a curve admitting arithmetic patches

The geometric side includes arithmetic descent of the numerical
exceptions. Finiteness alone does not assert this descent.
-/

namespace ZilberPink.Coordinates

open Set

namespace ModelObj

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} (hB : B.M.StableOverAlgebraics)
    (hd : sdim (whole B.X) ≤ 1)

include hB hd in
theorem point_jets_iff_finite_defined
    (hp : ∀ x, ∃ (d : ℕ) (L : B.M.ImmersedPlot (whole B.X) x d), Nonempty (V.ArithmeticPatch L)) :
    V.HasPointJetBounds ∧ V.NumericalHeightBound ∧ B.NumericalBoundaryComparison V ↔
      V.data.numerical.Finite ∧
        ∀ Z ∈ V.data.numerical, Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  constructor
  · rintro ⟨hj,hh,hb⟩
    exact ⟨finite_numerical_of_point_jets hB hd hj hh hb,fun _ h => hj.defined_numerical B.smooth hB hd h⟩
  rintro ⟨hf,ha⟩
  exact ⟨Variation.hasPointJetBounds_of_finite B.smooth hB hd hp hf ha,
    Variation.numericalHeightBound_of_finite hf,numericalBoundaryComparison_of_finite hf⟩

include hB hd in
theorem domainConclusion_of_point_jets (hj : V.HasPointJetBounds) (hh : V.NumericalHeightBound)
    (hb : B.NumericalBoundaryComparison V)
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  have hp := (V.period_le_sdim (whole B.X)).trans hd
  apply (V.chosenConclusion_iff hΓ B.smooth).mpr
  refine ⟨?_,V.singular_proper_of_period_le_one B.smooth hΓ hl hp⟩
  apply (V.imageConclusion_curve_iff_finite_optima B.smooth hd z
    (V.isClosed_hodgeSingular_preimage_one B.smooth hΓ hl hp)).mpr
  rw [V.optima_curve_eq_insert_numerical B.smooth hd]
  exact (finite_numerical_of_point_jets hB hd hj hh hb).insert _

end ModelObj

namespace Variation

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r s : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M r)

theorem finiteOptima_of_curve_point_jets (hs : M.Smooth) (hp : V.data.p (whole X) = 1)
    {f : T → X} (hf : N.RegularInCharts M f) (hn : (V.pullback hf).data.p (whole T) ≠ 0) (ht : N.Smooth)
    {B : ModelObj} (W : Variation B.M s) (hd : sdim (whole B.X) ≤ 1)
    {g : T → B.X} (hg : N.RegularInCharts B.M g)
    (hr : (W.pullback hg).LocalHodgeRepresentation (V.pullback hf)) (hB : B.M.StableOverAlgebraics)
    (hj : W.HasPointJetBounds) (hh : W.NumericalHeightBound) (hb : B.NumericalBoundaryComparison W) :
    V.FiniteOptima :=
  V.finiteOptima_of_curve_representation hs hp hf hn ht W hd hg hr
    (ModelObj.finiteOptima_of_point_jets hB hd hj hh hb univ isClosed_univ)

end Variation
end ZilberPink.Coordinates
