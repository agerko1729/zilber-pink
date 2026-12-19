import ZilberPink.AACAlphabet
import ZilberPink.ZTSystems

/-!
# Finiteness of rational local systems underlying integral variations

This is the whole-variation case of Deligne's monodromy
finiteness theorem on a fixed smooth irreducible base.
The weight, Hodge numbers and polarization are unrestricted.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (hs : M.Smooth) (r : ℕ)

include hs

theorem finite_VHS_characters (x : M.Points) :
    (range (fun V : Variation M r => V.pointedCharacter (Homeomorph.refl M.Points) x)).Finite := by
  obtain ⟨S,h,g⟩ := M.finite_alphabet hs x
  exact TraceBound.finite_characters hs (Homeomorph.refl M.Points) x r h g

theorem finite_rational_systems : ∃ L : Finset (Variation M r), ∀ V : Variation M r,
    ∃ W ∈ L, Nonempty (V.RationalTransportIso W) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨S,h,g⟩ := M.finite_alphabet hs (M.point x)
  exact TraceBound.finite_systems hs (Homeomorph.refl M.Points) (M.point x) r h g

theorem finite_full_variations (x : X) :
    ∃ L : Finset (Variation M r), (∀ W ∈ L, W.weight = 0 ∧ W.FullMonodromyLie hs x) ∧
      ∀ V : Variation M r, V.weight = 0 → V.FullMonodromyLie hs x →
        ∃ W ∈ L, ∃ J : V.RationalTransportIso W, ∀ (y : X) (p : ℤ),
          (J.change y).l.mulVec '' piece V.label (V.H y y) p = piece W.label (W.H y y) p := by
  obtain ⟨S,h,g⟩ := M.finite_alphabet hs (M.point x)
  exact TraceBound.finite_full_variations hs (Homeomorph.refl M.Points) (M.point x) r h g

end ZilberPink.Coordinates.ProjectiveModel
