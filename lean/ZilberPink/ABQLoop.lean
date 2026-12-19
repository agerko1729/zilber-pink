import ZilberPink.ABQRealize
import ZilberPink.ABLGroup

/-!
# Geometric realization of a finite dyadic marking

In the compact dyadic group built from geometric
monodromy, a single based loop realizes any prescribed
marking and the corresponding tests on all shorter bands.
This conclusion does not assert an arithmetic return.
-/

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

open DyadicOrbit.MatrixRows

theorem exists_loop_mark {d : ℕ} (S : (action (V.dyadicMatrices hs z) d).Translates)
    (m : ℕ) (g : V.dyadicGroup hs z) :
    ∃ (γ : Path (M.point z) (M.point z)) (hγ : V.transportChange γ ∈ V.genericLoops hs z),
      let h := inClosure (V.dyadicLoops hs z) ⟨V.transportChange γ,hγ⟩
      let A := action (V.dyadicMatrices hs z) d
      S.mark m h = S.mark m g ∧ ∀ c j, j ≤ m → (A.wireRow c j 1).comp (A.wireAct c j h) = A.wireRow c j g := by
  obtain ⟨j,hj⟩ := closedGroup_mark (V.dyadicLoops hs z) S m g
  obtain ⟨γ,hγ⟩ := j.property.2
  have hm : V.transportChange γ ∈ V.genericLoops hs z := hγ.symm ▸ j.property
  have he : (⟨V.transportChange γ,hm⟩ : V.genericLoops hs z) = j := Subtype.ext hγ
  refine ⟨γ,hm,?_⟩
  rw [he]
  exact ⟨hj,fun c _ h => S.wire_transport c h hj⟩

end
end ZilberPink.Coordinates.Variation
