import ZilberPink.ABQRealize
import ZilberPink.ACNIndex
import ZilberPink.ABLGroup
import ZilberPink.AANLoopChange
import ZilberPink.LevelReturnMatrices

/-!
# Ordinary based loops controlling the short dyadic bands
-/

namespace ZilberPink.Coordinates.Variation

open Module Function Set Trace DyadicOrbit.MatrixRows
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (x : X)

def genericPi := (V.genericLoops hs x).comap (V.loopChange x)

theorem genericPi_index : (V.genericPi hs x).index = (V.genericLoops hs x).relIndex (V.monodromyGroup x) := by
  rw [genericPi,Subgroup.index_comap,MonoidHom.range_eq_map,V.loopChange_top]

instance : (V.genericPi hs x).FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr ((V.genericPi_index hs x).trans_ne (V.genericLoops_index hs x))

theorem genericPi_bound : (V.genericPi hs x).index ≤ 3^(r*r) :=
  (V.genericPi_index hs x).le.trans (V.genericLoops_index_le hs x)

def genericPiImage : V.genericPi hs x →* V.genericLoops hs x where
  toFun g := ⟨V.loopChange x g.val,g.property⟩
  map_one' := Subtype.ext (map_one (V.loopChange x))
  map_mul' a b := Subtype.ext (map_mul (V.loopChange x) a.val b.val)

theorem genericPi_surjective : Surjective (V.genericPiImage hs x) := by
  intro k
  have h : k.val ∈ V.monodromyGroup x := k.property.2
  rw [← V.loopChange_top] at h
  obtain ⟨a,_,ha⟩ := h
  have ha' : V.loopChange x a ∈ V.genericLoops hs x := ha.symm ▸ k.property
  exact ⟨⟨a,ha'⟩,Subtype.ext ha⟩

def shortBandPi : V.genericPi hs x →* V.dyadicGroup hs x where
  toFun g := inClosure (V.dyadicLoops hs x) (V.genericPiImage hs x g)
  map_one' := Subtype.ext (map_one ((V.dyadicLoops hs x).toHomUnits.comp (V.genericPiImage hs x)))
  map_mul' a b := Subtype.ext (map_mul ((V.dyadicLoops hs x).toHomUnits.comp (V.genericPiImage hs x)) a b)

theorem mark_ordinary {d : ℕ} (S : (action (V.dyadicMatrices hs x) d).Translates)
    (m : ℕ) (g : V.dyadicGroup hs x) : ∃ a, S.mark m (V.shortBandPi hs x a) = S.mark m g := by
  obtain ⟨j,hj⟩ := closedGroup_mark (V.dyadicLoops hs x) S m g
  obtain ⟨a,rfl⟩ := V.genericPi_surjective hs x j
  exact ⟨a,hj⟩

end
end ZilberPink.Coordinates.Variation
