import ZilberPink.PeriodMovingCover
import ZilberPink.BKUAnchorSimplePullback
import ZilberPink.MatchingLieDominant
import ZilberPink.SurjectiveDominating
import ZilberPink.PeriodSlicePieces

/-!
# Monodromy Lie algebras under a further map with the same image closure

Use a smooth piece of the common image and a dominant
lift in each direction. This also handles a source point
mapping into the singular locus of the image closure.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function Module
noncomputable section

variable {A B C : ModelObj} {r : ℕ} (V : Variation A.M r) {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f)

theorem monodromyDimension_constant (x y : A.X) : V.monodromyDimension x = V.monodromyDimension y := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth x
  exact (D.rank_at x).trans (D.rank_at y).symm

theorem monodromyDimension_le_of_dense_preimage {g : C.X → A.X} (hg : C.M.RegularInCharts A.M g)
    (hd : Dense (g ⁻¹' range f)) (x : B.X) (y : C.X) :
    (V.pullback hg).monodromyDimension y ≤ (V.pullback hf).monodromyDimension x := by
  obtain ⟨D,u,v,hu,hv,ht,he⟩ := hf.exists_dominant_lift_of_dense hg hd
  obtain ⟨z, _⟩ := (whole D.X).isIrreducible.1
  have h : (V.pullback hf).pullback hu = (V.pullback hg).pullback hv :=
    V.pullback_comp_eq hf hu (hg.comp hv) he
  rw [(V.pullback hg).monodromyDimension_constant y (v z),
    (V.pullback hf).monodromyDimension_constant x (u z)]
  unfold monodromyDimension
  rw [← (V.pullback hg).pullback_monodromy_lie_of_dense hv ht z, ← h]
  exact Submodule.finrank_mono ((V.pullback hf).lie_monodromy_pullback_le hu z)

theorem monodromyDimension_eq_of_piece {Y : Subvariety A.X}
    (he : closure (range f) = (Y : Set A.X)) (P : SmoothPiece A Y) (x : B.X) (y : P.B.X) :
    (V.pullback hf).monodromyDimension x = (V.pullback P.regular).monodromyDimension y :=
  le_antisymm (V.monodromyDimension_le_of_dense_preimage P.regular hf (P.dense_above hf he) y x)
    (V.monodromyDimension_le_of_dense_preimage hf P.regular (P.dense_preimage he) x y)

theorem pullback_monodromy_lie_of_same_image {g : C.X → B.X} (hg : C.M.RegularInCharts B.M g)
    (he : closure (range (f ∘ g)) = closure (range f)) (z : C.X) :
    lieSpace (((V.pullback hf).pullback hg).rational_algebraicMonodromy z) =
      lieSpace ((V.pullback hf).rational_algebraicMonodromy (g z)) := by
  let Y := hf.imageClosure (whole B.X)
  have hy : closure (range f) = (Y : Set A.X) := by
    change closure (range f) = closure (f '' univ)
    rw [image_univ]
  obtain ⟨P⟩ := A.exists_smoothPiece Y
  obtain ⟨x, _⟩ := (whole P.B.X).isIrreducible.1
  apply Submodule.eq_of_le_of_finrank_eq ((V.pullback hf).lie_monodromy_pullback_le hg z)
  exact (V.monodromyDimension_eq_of_piece (hf.comp hg) (he.trans hy) P z x).trans
    (V.monodromyDimension_eq_of_piece hf hy P (g z) x).symm

end
end ZilberPink.Coordinates.Variation
