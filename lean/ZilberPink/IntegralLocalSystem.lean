import ZilberPink.IntegralSheafBasis
import ZilberPink.IntegralSheafTrivial

/-!
# Equivalence with the locally constant sheaf of free integral lattices
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

variable {S : B.Presheaf AddCommGrpCat.{0}} {U : Opens B}

def ConstantOn.marking (C : ConstantOn S r U) : Marking S r U where
  basisSections := C.vectors
  bijective x hx := by
    constructor
    · intro v w he
      obtain ⟨T,ht,i,j,hu⟩ := S.germ_eq x hx hx _ _ he
      have hh := congrArg (fun u => C.read T i.le u ⟨x,ht⟩) hu
      dsimp only at hh
      rwa [C.res i le_rfl,C.res j le_rfl,C.read_vector,C.read_vector] at hh
    intro v
    obtain ⟨V,hv,hw,s,hs⟩ := S.exists_le_germ_eq v hx
    exact ⟨_,(C.germ_vector hv x hw s).symm.trans hs⟩

theorem localSystem_iff_frames (A : B.Sheaf AddCommGrpCat.{0}) :
    LocalSystem A.presheaf r ↔ Nonempty (Frames A.presheaf r) := by
  refine ⟨fun h => (locallyMarked_iff _).mp ?_,fun ⟨F⟩ => F.localSystem⟩
  intro x
  obtain ⟨V,hv,⟨C⟩⟩ := h x
  exact ⟨V,hv,⟨C.marking⟩⟩

end LatticeSheaf
end
end ZilberPink.Coordinates
