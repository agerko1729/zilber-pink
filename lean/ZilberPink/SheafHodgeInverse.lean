import ZilberPink.SheafHodgeVariation

/-!
# Constructing the sheaf and recovering every coordinate variation
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

variable (V : Variation M r)

def sheafCocycle : LatticeSheaf.Cocycle M.analyticBase r where
  U i := ⟨M.value ⁻¹' V.patch (M.value i),(M.isOpen_points_iff _).mpr (V.openPatch _)⟩
  covers i := V.covers (M.value i)
  c i j x := V.change (M.value i) (M.value j) (M.value x)
  self _ _ hi := V.id_change _ _ hi
  comp _ _ _ _ hi hj hk := V.cocycle _ _ _ _ hi hj hk
  near _ _ x hi hj := (M.eventually_point_iff (M.value x) _).mpr (V.locallyConstant _ _ _ hi hj)

def latticeSheaf : M.analyticBase.Sheaf AddCommGrpCat.{0} := LatticeSheaf.sheaf V.sheafCocycle.T

theorem locallyMarked : LatticeSheaf.LocallyMarked V.latticeSheaf.presheaf r :=
  (LatticeSheaf.locallyMarked_iff _).mpr ⟨V.sheafCocycle.frames⟩

variable [IrreducibleSpace X] (hs : M.Smooth)

def toSheaf : SheafVariation M r where
  lattice := V.latticeSheaf
  frames := V.sheafCocycle.frames
  weight := V.weight
  label := V.label
  Q := V.Q
  H := V.H
  polarized := V.polarized
  isometry := V.isometry
  compatibility := V.compatibility
  sections x := by
    obtain ⟨P⟩ := hs.2.exists_local_plot x
    obtain ⟨B,hB⟩ := V.transversality x _ P.g P.plot
      (P.plot.eventually_of_near (P.center.symm ▸ V.openPatch x x (V.covers x)))
    exact ⟨_,P,hB.generated,hB.sections⟩

/-- All coordinate data, including the chosen integral changes, agree. -/
theorem toSheaf_variation : (V.toSheaf hs).variation = V := rfl

end Variation

/-- In the other direction the original sheaf is recovered up to
a natural isomorphism on all classical open subsets. -/
def SheafVariation.latticeIso (D : SheafVariation M r) :
    CategoryTheory.Iso D.lattice D.variation.latticeSheaf :=
  D.frames.iso
end
end ZilberPink.Coordinates
