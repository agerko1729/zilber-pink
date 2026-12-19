import ZilberPink.AACGeneration
import ZilberPink.AABConclusion

/-!
# Finite generation of the fundamental group

This applies to every smooth irreducible quasi-projective
base in the coordinate model, with no compactness assumption.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    (M : ProjectiveModel X n) (hs : M.Smooth)

include hs

theorem fundamental_fg (x : M.Points) : Group.FG (FundamentalGroup _ x) := by
  apply M.fg_of_polynomial hs _ x
  intro d p w
  obtain ⟨S, hS, he⟩ := PathCover.finite_alphabet_polynomial p w
  exact Group.fg_iff_monoid_fg.mpr (Monoid.fg_iff.mpr ⟨S, he, hS⟩)

theorem finite_alphabet (x : M.Points) :
    ∃ S : Set (FundamentalGroup _ x), S.Finite ∧ Submonoid.closure S = ⊤ := by
  obtain ⟨S,he,hS⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (M.fundamental_fg hs x))
  exact ⟨S,hS,he⟩

end ZilberPink.Coordinates.ProjectiveModel
