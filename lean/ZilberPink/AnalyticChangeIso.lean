import ZilberPink.AnalyticChange

/-!
# Isomorphisms of reduced analytic locally ringed spaces
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
namespace AnalyticFunctions

variable {B C : TopCat.{0}} (H : AnalyticFunctions B) (K : AnalyticFunctions C) (e : B ≃ₜ C)

variable {H K e} (h : H.PreservesGerms K e)

def PreservesGerms.presheafIso : K.presheaf ≅ (TopCat.isoOfHomeo e).hom _* H.presheaf :=
  NatIso.ofComponents (fun U =>
    (h.sectionsEquiv (U := U.unop) (W := (Opens.map (TopCat.isoOfHomeo e).hom).obj U.unop)
      (fun _ => Iff.rfl)).toCommRingCatIso) (by
    intro U W i
    ext f
    rfl)

def PreservesGerms.iso : H.space ≅ K.space :=
  LocallyRingedSpace.isoOfSheafedSpaceIso <|
    SheafedSpace.isoMk (PresheafedSpace.isoOfComponents (TopCat.isoOfHomeo e) h.presheafIso.symm)

theorem PreservesGerms.iso_apply (x : B) : h.iso.hom.base x = e x := rfl

end AnalyticFunctions
end
end ZilberPink.Coordinates
