import ZilberPink.SpreadGraphMap
import ZilberPink.InjectivePlotLift
import ZilberPink.AAICompletedSheet
import ZilberPink.MRMoving
import ZilberPink.MRTrace
import ZilberPink.TRArithmetic

/-!
# Faithful spreads for covers of stable models

No arithmetic assumption is imposed on the source or
the covering map. All integral variations on the source
have finite trace orbit on the same dense piece and the
same spread of that piece.
-/

namespace ZilberPink.Coordinates

open Set Function DirectImage
noncomputable section

variable {A B : ModelObj} {r q : ℕ} {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f}

theorem DirectImage.Charts.pi_mark (C : DirectImage.Charts hf q) (V : Variation A.M r)
    (x : A.X) (g : A.M.Loops x) :
    ((C.push V).pullback hf).piMatrices (A.M.point x) g * insertAt (C.mark x) =
      insertAt (C.mark x) * V.piMatrices (A.M.point x) g := by
  have h := congrArg (fun T : Matrix (Fin (q*r)) (Fin r) ℤ => T.map (Int.castRingHom ℂ))
    (C.integral_mark V x g).symm
  dsimp only at h
  rw [Matrix.map_mul,Matrix.map_mul,insertAt_map,Variation.integerPiMatrices_cast,
    Variation.integerPiMatrices_cast] at h
  rw [Variation.piMatrices_pullback]
  exact h

theorem DirectImage.Charts.moving_comparison (C : DirectImage.Charts hf q)
    {V : Variation A.M r} {z : A.X} (E : V.MonodromySplit A.smooth z) :
    ((C.push E.moving.variation).pullback hf).LocalHodgeRepresentation E.moving.variation := by
  let U := E.moving.variation
  obtain ⟨J,hJ⟩ := ((C.push U).pullback hf).exists_loopMap_of_injective U z
    (insertAt (C.mark z)) (insertAt_injective _) (fun γ => C.pi_mark U z (.fromPath (Path.Homotopic.Quotient.mk γ)))
  exact E.representation_of_loopMap hJ E.moving.weighted.weight

theorem DirectImage.Charts.finiteOptima (C : DirectImage.Charts hf q) (hb : B.M.StableOverAlgebraics)
    {V : Variation A.M r} {z : A.X} (E : V.MonodromySplit A.smooth z)
    (ha : B.ArithmeticJointFinite (⟨_,C.push E.moving.variation,E.moving.weighted.weight⟩ : WeightedVariation B.M 0)) :
    V.FiniteOptima :=
  E.finiteOptima_iff.mp (A.finiteOptima_plus_of_representation_joint B
    ⟨_,C.push E.moving.variation,E.moving.weighted.weight⟩ E.moving.weighted E.fixed.weighted hf hb
    (C.moving_comparison E) E.zero ha)

variable (A B) (hf : A.M.RegularInCharts B.M f)

theorem ModelObj.exists_cover_spread (hb : B.M.StableOverAlgebraics)
    (hc : IsCoveringMap hf.onPoints) (y : B.X) (hy : (f ⁻¹' {y}).Finite) :
    ∃ (P : SmoothPiece A (whole A.X)) (q : ℕ), ∀ z : P.B.X, ∃ D : FaithfulSpread P.B z,
      ∀ (r : ℕ) (V : Variation A.M r), D.FiniteTraceOrbit (V.pullback P.regular) ∧
        ∃ (W : Variation D.S.M (q*r)) (T : Matrix (Fin (q*r)) (Fin r) ℂ),
          W.weight = V.weight ∧ Injective T.mulVec ∧ ∀ n : P.B.M.Loops z,
            (W.pullback D.regular_i).piMatrices (P.B.M.point z) n * T =
              T * (V.pullback P.regular).piMatrices (P.B.M.point z) n := by
  obtain ⟨q,⟨C⟩⟩ := hf.exists_directImageCharts hc (B.M.point y) hy
  obtain ⟨P,hP⟩ := A.exists_spread_pullbacks B hf hb
  refine ⟨P,q,fun z => ?_⟩
  obtain ⟨D,hD⟩ := hP z
  refine ⟨D,fun r V => ?_⟩
  obtain ⟨W,he,_⟩ := hD _ (C.push V)
  let T := insertAt (r := r) (K := ℂ) (C.mark (P.val z))
  have hi : Injective T.mulVec := insertAt_injective _
  have h (n : P.B.M.Loops z) : (W.pullback D.regular_i).piMatrices (P.B.M.point z) n * T =
      T * (V.pullback P.regular).piMatrices (P.B.M.point z) n := by
    rw [he,Variation.piMatrices_pullback,V.piMatrices_pullback]
    exact C.pi_mark V (P.val z) (P.regular.loops z n)
  exact ⟨D.finite_of_inclusion _ W T hi h,W,T,congrArg Variation.weight he,hi,h⟩

end
end ZilberPink.Coordinates
