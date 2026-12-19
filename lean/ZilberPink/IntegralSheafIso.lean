import ZilberPink.IntegralSheafEvaluation

/-!
# Reconstruction of the original abelian sheaf
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

namespace Frames

open TopCat.Presheaf

variable {S : B.Presheaf AddCommGrpCat.{0}} (F : Frames S r)

theorem stalk_bijective (x : B) : Bijective ((stalkFunctor AddCommGrpCat x).map F.hom) := by
  constructor
  · intro a b h
    obtain ⟨U,hu,s,rfl⟩ := S.exists_germ_eq a
    obtain ⟨V,hv,t,rfl⟩ := S.exists_germ_eq b
    rw [stalkFunctor_map_germ_apply,stalkFunctor_map_germ_apply] at h
    exact (F.basis x).symm.injective ((germ_iff_value F.T hu hv (F.eval U s) (F.eval V t)).mp h)
  intro b
  obtain ⟨U,hu,s,rfl⟩ := (LatticeSheaf.presheaf F.T).exists_germ_eq b
  let v : sections F.T U := s
  let t := (F.marking x).basisSections (v.1 ⟨x,hu⟩)
  refine ⟨S.germ (F.U x) x (F.covers x) t,?_⟩
  rw [stalkFunctor_map_germ_apply]
  apply (germ_iff_value F.T (F.covers x) hu (F.eval _ t) v).mpr
  exact (F.basis x).symm_apply_apply _

variable {A : B.Sheaf AddCommGrpCat.{0}} (E : Frames A.presheaf r)

def toFlat : A ⟶ sheaf E.T := ⟨E.hom⟩

theorem isIso_toFlat : IsIso E.toFlat := by
  haveI (x : B) : IsIso ((stalkFunctor AddCommGrpCat x).map E.toFlat.1) := by
    let f := (stalkFunctor AddCommGrpCat x).map E.toFlat.1
    haveI : IsIso ((forget AddCommGrpCat).map f) := (isIso_iff_bijective _).mpr (E.stalk_bijective x)
    exact isIso_of_reflects_iso f (forget AddCommGrpCat)
  exact isIso_of_stalkFunctor_map_iso E.toFlat

/-- An isomorphism in Mathlib's category of sheaves of abelian
groups. It respects restriction on all opens. -/
def iso : A ≅ sheaf E.T :=
  letI := E.isIso_toFlat
  asIso E.toFlat

end Frames

end LatticeSheaf
end
end ZilberPink.Coordinates
