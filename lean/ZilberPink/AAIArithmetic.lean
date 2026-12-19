import ZilberPink.AAIOvergroup
import ZilberPink.AALNumberField
import ZilberPink.AALPuncturedCurve

/-!
# Arithmetic choice of the curve for the direct image

The equations, projection, marked points and punctures
admit the common number field recorded by FieldData.
The profinite loop maps and the direct image use their
complex points.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem StableOverAlgebraics.exists_arithmetic_line (hM : M.StableOverAlgebraics) (hs : M.Smooth) :
    ∃ D : M.LineRestriction, D.curve.Arithmetic hM ∧ Nonempty D.curve.FieldData ∧
      0 ∈ D.curve.P ∧ 1 ∈ D.curve.P ∧ 0 < D.q := by
  obtain ⟨A,hA,h₀,h₁⟩ := hM.exists_surjective_curve_two_punctures hs
  obtain ⟨q,⟨C⟩⟩ := A.proj.exists_charts
  let D : M.LineRestriction := ⟨A,q,C⟩
  exact ⟨D,hA,hA.exists_fieldData,h₀,h₁,D.degree_pos⟩

end ZilberPink.Coordinates.ProjectiveModel
