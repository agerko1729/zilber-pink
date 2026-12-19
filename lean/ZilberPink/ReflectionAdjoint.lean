import ZilberPink.ReflectionHodge
import ZilberPink.ScottLine

/-!
# Arithmetic realization from a single reflection on the thrice punctured sphere
-/

namespace ZilberPink.Coordinates

namespace AffineLine

theorem exists_arithmeticAdjoint_of_reflection {x : Space Fricke.points} {r : ℕ}
    (hx : IsAlgebraic ℚ (planePoint x).val) (V : Variation (model Fricke.points) r)
    (h : HasReflection V x) :
    ∃ D : V.MonodromySplit (smooth Fricke.points) x, HasAdjoint algebraic_zero_one hx D :=
  exists_arithmeticAdjoint_of_finiteTrace _ hx (finite_traceOrbit_of_reflection hx V h)

end AffineLine

namespace ProjectiveModel.CurveProjection.Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {G : M.CurveProjection Fricke.points} (h : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
    {hs : M.Smooth}

theorem hasAdjoint_of_reflection_pullback (V : Variation (AffineLine.model Fricke.points) r)
    (D : (V.pullback G.regular).MonodromySplit hs x)
    (hr : AffineLine.HasReflection V (G.f x)) : h.HasAdjoint hx D :=
  h.hasAdjoint_of_finiteTrace hx D (h.finiteTrace_of_pullback hx V
    (AffineLine.finite_traceOrbit_of_reflection (h.planePoint_algebraic hx) V hr))

theorem hasAdjoint_of_reflection_push {q : ℕ} (C : DirectImage.Charts G.regular q)
    {V : Variation M r} (D : V.MonodromySplit hs x)
    (hr : AffineLine.HasReflection (C.push V) (G.f x)) : h.HasAdjoint hx D :=
  h.hasAdjoint_of_finiteTrace hx D (h.finiteTrace_of_push hx hs C V
    (AffineLine.finite_traceOrbit_of_reflection (h.planePoint_algebraic hx) (C.push V) hr))

end ProjectiveModel.CurveProjection.Arithmetic
end ZilberPink.Coordinates
