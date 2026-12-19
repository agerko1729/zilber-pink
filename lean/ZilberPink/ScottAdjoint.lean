import ZilberPink.ScottIndex
import ZilberPink.FrickeProjection

/-!
# Arithmetic realization of the moving adjoint under ordinary rigidity
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (h : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
    {hs : M.Smooth}

theorem hasAdjoint_of_rigid_pullback (V : Variation (AffineLine.model P) r)
    (D : (V.pullback G.regular).MonodromySplit hs x)
    (hi : Scott.Irreducible (V.piMatrices ((AffineLine.model P).point (G.f x))))
    (hr : 0 < AffineLine.rigidityIndex V (G.f x)) : h.HasAdjoint hx D :=
  h.hasAdjoint_of_finiteTrace hx D (h.finiteTrace_of_pullback hx V
    (AffineLine.finite_traceOrbit_of_index h.punctures (h.planePoint_algebraic hx) V hi hr))

theorem hasAdjoint_of_rigid_push {q : ℕ} (C : DirectImage.Charts G.regular q)
    {V : Variation M r} (D : V.MonodromySplit hs x)
    (hi : Scott.Irreducible ((C.push V).piMatrices ((AffineLine.model P).point (G.f x))))
    (hr : 0 < AffineLine.rigidityIndex (C.push V) (G.f x)) : h.HasAdjoint hx D :=
  h.hasAdjoint_of_finiteTrace hx D (h.finiteTrace_of_push hx hs C V
    (AffineLine.finite_traceOrbit_of_index h.punctures (h.planePoint_algebraic hx) (C.push V) hi hr))

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
