import ZilberPink.SpreadBetti
import ZilberPink.SpreadInduction
import ZilberPink.DenseRealization

/-!
# Finiteness from horizontal extension and arithmetic tests

The test is confined to the induced loop representation
on one stable total space for each faithful pullback.
-/

namespace ZilberPink.Coordinates

open Set Function Arithmetic
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r}

namespace FaithfulSpread.MovingLift

variable {z : A.X} {E : V.MonodromySplit A.smooth z} {D : FaithfulSpread A z}
    (L : D.MovingLift E) (F : CosetFrames L.H)

theorem exists_induced (hf : L.HasFlags) :
    ∃ W : Variation D.S.M (F.q * E.s), W.weight = 0 ∧ W.integerPiMatrices (D.i z) = F.induce L.marking.σ := by
  obtain ⟨a,G,hG⟩ := hf
  have ha : G.RationalAction L.extension.matrixAction := by
    intro g
    refine ⟨D.isometry_of_closure _ (L.geometric g),?_⟩
    intro x p
    exact (RationalChange.ofRepresentation _ g).piece_image_of_step (G.polarized _) (G.polarized _)
      (hG g x) p
  letI := D.S.M.pathConnected_points
  obtain ⟨R⟩ := PathCover.exists_deckSections (D.S.M.point (D.i z)) (TraceBound.base_hasBasis D.S.smooth)
  let H := (G.change L.marking.e).induced F
  exact ⟨H.variation (F.induce L.marking.σ) (G.induced_action F ha L.marking) R,rfl,H.integerPi_eq _ _ _⟩

theorem induced_comparison (W : Variation D.S.M (F.q * E.s)) (hw : W.weight = 0)
    (he : W.integerPiMatrices (D.i z) = F.induce L.marking.σ) :
    (W.pullback D.regular_i).LocalHodgeRepresentation E.moving.variation := by
  obtain ⟨T,hi,h⟩ := L.induced_inclusion F
  let X := T.map (Int.castRingHom ℂ)
  have hc (g : A.M.Loops z) : (W.pullback D.regular_i).piMatrices (A.M.point z) g * X =
      X * E.moving.variation.piMatrices (A.M.point z) g := by
    rw [W.piMatrices_pullback]
    change W.piMatrices (D.S.M.point (D.i z)) (D.toPointedSpread.fiberLoops g) * T.map (Int.castRingHom ℂ) =
      T.map (Int.castRingHom ℂ) * E.moving.variation.piMatrices (A.M.point z) g
    rw [← W.integerPiMatrices_cast,he,← E.moving.variation.integerPiMatrices_cast,← Matrix.map_mul,h,Matrix.map_mul]
  obtain ⟨J,hJ⟩ := (W.pullback D.regular_i).exists_loopMap_of_injective E.moving.variation z X hi
    (fun γ => hc (.fromPath (Path.Homotopic.Quotient.mk γ)))
  exact E.representation_of_loopMap hJ hw

def InducedFinite : Prop :=
  ∀ (W : Variation D.S.M (F.q * E.s)) (hw : W.weight = 0),
    W.integerPiMatrices (D.i z) = F.induce L.marking.σ → D.S.ArithmeticJointFinite ⟨_,W,hw⟩

theorem finiteOptima_of_induced (hf : L.HasFlags) (ha : L.InducedFinite F) : V.FiniteOptima := by
  obtain ⟨W,hw,he⟩ := L.exists_induced F hf
  exact E.finiteOptima_iff.mp (A.finiteOptima_plus_of_representation_joint D.S ⟨_,W,hw⟩ E.moving.weighted
    E.fixed.weighted D.regular_i D.stableS (L.induced_comparison F W hw he) E.zero (ha W hw he))

end FaithfulSpread.MovingLift

variable (V)

theorem Variation.finiteOptima_of_faithful_induction
    (h : ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
      (∀ z, Nonempty (FaithfulSpread B z)) →
        ∃ (z : B.X) (D : FaithfulSpread B z) (E : (V.pullback hf).MonodromySplit B.smooth z)
          (L : D.MovingLift E) (F : CosetFrames L.H), L.HasFlags ∧ L.InducedFinite F) :
    V.FiniteOptima := by
  apply V.finiteOptima_iff_faithful_pullbacks.mpr
  intro B f hf hp
  obtain ⟨_,_,_,L,F,ht,ha⟩ := h B f hf hp
  exact L.finiteOptima_of_induced F ht ha _ isClosed_univ

end
end ZilberPink.Coordinates
