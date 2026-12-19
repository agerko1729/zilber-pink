import ZilberPink.ArithmeticLineAction
import ZilberPink.ArithmeticTraceCurve
import ZilberPink.AAIOrbit

/-!
# Finite trace orbit passes from the direct image to the variation on the curve
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

open DirectImage

abbrev lineAction := AffineLine.galoisAction hG.punctures (x := G.f x) (hG.planePoint_algebraic hx)

theorem finiteTrace_of_push (hs : M.Smooth) {q : ℕ} (C : Charts G.regular q) (V : Variation M r)
    (hf : (traceOrbit (hG.lineAction hx) (matrixTrace ((C.push V).dyadicPi (G.f x)))).Finite) :
    hG.FiniteTrace hx V := by
  let ρ := ((C.push V).dyadicPi (G.f x)).comp (G.regular.completed x)
  have hr : TraceSeparates ρ := by
    unfold ρ
    rw [← Variation.dyadicPi_pullback]
    exact Variation.dyadicPi_separates _ _ hs
  have hw : (traceOrbit (hG.galoisAction hx) (matrixTrace ρ)).Finite := by
    apply (hf.image (fun χ => χ ∘ G.regular.completed x)).subset
    rintro _ ⟨g,rfl⟩
    refine ⟨_,mem_range_self g.val,funext fun y => ?_⟩
    exact congrArg (matrixTrace ((C.push V).dyadicPi (G.f x))) (hG.completed_galoisAction hx g y).symm
  let A := insertAt (r := r) (K := ℚ_[2]) (C.mark x)
  refine finite_traceOrbit_submatrix _ ρ (V.dyadicPi x) hr (Matrix.toLin' A) (insertAt_injective _) ?_ hw
  intro y w
  change A.mulVec _ = Matrix.mulVec _ (A.mulVec w)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,C.dyadic_mark V x y]
  rfl

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
