import ZilberPink.AADArithmetic
import ZilberPink.MRCover
import ZilberPink.AAIPi

/-!
# Finiteness from equality of characters on a cover

The two variations can have different weights. The regular
cover of the source only needs to be onto with finite fibers.
Its map into the arithmetic model need not be an embedding.
-/

namespace ZilberPink.Coordinates

open Set Function

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

structure CoverCharacter where
  C : ModelObj
  f : C.X → A.X
  map : C.M.RegularInCharts A.M f
  onto : Surjective f
  finite : ∀ x, (f ⁻¹' {x}).Finite
  z : C.X
  B : ModelObj
  stable : B.M.StableOverAlgebraics
  weight : ℤ
  W : WeightedVariation B.M weight
  g : C.X → B.X
  regular : C.M.RegularInCharts B.M g
  traces : ∀ u : C.M.Loops z, (W.V.integerPiMatrices (g z) (regular.loops z u)).trace =
    (V.integerPiMatrices (f z) (map.loops z u)).trace

theorem Variation.traces_of_integer {s : ℕ} (U : Variation A.M s) (z : A.X)
    (h : ∀ u : A.M.Loops z, (V.integerPiMatrices z u).trace = (U.integerPiMatrices z u).trace) :
    V.EqualLoopTraces U := by
  have he (γ : Path (A.M.point z) (A.M.point z)) : (V.transportChange γ).l.trace = (U.transportChange γ).l.trace := by
    let u := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    have he := congrArg (Int.castRingHom ℂ) (h u)
    rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace,V.integerPiMatrices_cast,U.integerPiMatrices_cast] at he
    exact he
  haveI := A.M.pathConnected_points
  intro x γ
  let η := PathConnectedSpace.somePath (A.M.point z) (A.M.point x)
  simpa only [Variation.trace_prefixed] using he ((η.trans γ).trans η.symm)

variable {V}

theorem CoverCharacter.finiteOptima (R : CoverCharacter V) (h : R.B.ArithmeticJointFinite R.W) :
    V.FiniteOptima := by
  apply Variation.FiniteOptima.of_finite_fibers R.map A.smooth R.onto R.finite
  let L := [WeightedVariation.pullback R.regular R.W]
  apply R.B.finiteOptima_of_pullback_traces R.stable R.W h R.C _ L
    (fun _ hu => ⟨R.g,R.regular,(List.mem_singleton.mp hu).symm⟩)
  rw [show WeightedVariation.sum L = WeightedVariation.pullback R.regular R.W from WeightedVariation.sum_singleton _]
  apply (R.W.V.pullback R.regular).traces_of_integer (V.pullback R.map) R.z
  intro u
  rw [Variation.integerPiMatrices_pullback,Variation.integerPiMatrices_pullback]
  exact R.traces u

end ZilberPink.Coordinates
