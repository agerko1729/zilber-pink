import ZilberPink.FrickeHodge
import ZilberPink.FrickeMoving

/-!
# The arithmetic adjoint on pointed covers of the thrice punctured sphere
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Trace ZilberPink.Arithmetic

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

theorem finiteTrace_of_pullback (V : Variation (AffineLine.model P) r)
    (h : (traceOrbit (hG.lineAction hx) (matrixTrace (V.dyadicPi (G.f x)))).Finite) :
    hG.FiniteTrace hx (V.pullback G.regular) := by
  unfold FiniteTrace
  rw [Variation.dyadicPi_pullback]
  refine (h.image (fun χ => χ ∘ G.regular.completed x)).subset ?_
  rintro _ ⟨g,rfl⟩
  refine ⟨_,mem_range_self g.val,funext fun y => ?_⟩
  exact congrArg (matrixTrace (V.dyadicPi (G.f x))) (hG.completed_galoisAction hx g y).symm

variable {G' : M.CurveProjection Fricke.points} (h : G'.Arithmetic)
    (V : Variation (AffineLine.model Fricke.points) 2)

theorem rank_two_pullback (hx' : M.AlgebraicPoint x) :
    h.FiniteTrace hx' (V.pullback G'.regular) :=
  h.finiteTrace_of_pullback hx' V (AffineLine.finite_traceOrbit_rank_two (h.planePoint_algebraic hx') V)

theorem hasAdjoint_rank_two_pullback [IrreducibleSpace X] {hs : M.Smooth} (hx' : M.AlgebraicPoint x)
    (D : (V.pullback G'.regular).MonodromySplit hs x) : h.HasAdjoint hx' D :=
  h.hasAdjoint_of_finiteTrace hx' D (h.rank_two_pullback V hx')

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
