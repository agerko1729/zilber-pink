import ZilberPink.DyadicPullRegular
import ZilberPink.AdjointTraceCriterion
import ZilberPink.SpectrumPullDescent
import ZilberPink.MotionSpectrumFixed
import ZilberPink.ConjugateBelyiReduction

/-! Transfer of the two arithmetic conclusions under punctured-line maps. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Arithmetic Fuchsian DirectImage

variable {P Q : Finset ℂ} {f : Space P → Space Q} (hf : (model P).RegularInCharts (model Q) f)
  (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hq : ∀ z ∈ Q, IsAlgebraic ℚ z)
  {r : ℕ} {x : Space P} {y : Space Q} (hx : IsAlgebraic ℚ (planePoint x).val)
  (hy : IsAlgebraic ℚ (planePoint y).val) (hn : ∃ u v, f u ≠ f v)

include hn in
theorem both_pullback_iff (V : Variation (model Q) r)
    (D : (V.pullback hf).MonodromySplit (smooth P) x) (E : V.MonodromySplit (smooth Q) y) :
    (HasAdjoint hp hx D ∧ ∃ T, FilteredLine.Presents D D.moving.variation.label T ∧ FilteredLine.Defined P T) ↔
    (HasAdjoint hq hy E ∧ ∃ T, FilteredLine.Presents E E.moving.variation.label T ∧ FilteredLine.Defined Q T) := by
  rw [hasAdjoint_iff_original_returns,hasAdjoint_iff_original_returns,hodgeReturns_pullback_iff hf hp hq V hx hy hn,
    FilteredLine.arithmetic_iff_original D hp,FilteredLine.arithmetic_iff_original E hq,
    ScottMotion.arithmetic_iff_omissions hp hx,ScottMotion.arithmetic_iff_omissions hq hy,
    ScottMotion.omitsDisks_pullback_iff hf (planePoint y) (planePoint x) hn]

include hn in
theorem hodgeReturns_of_push {n : ℕ} (C : Charts hf n) (V : Variation (model P) r)
    (hv : HodgeReturns hq hy (C.push V)) : HodgeReturns hp hx V := by
  let W := (C.push V).pullback hf
  have hw := (hodgeReturns_pullback_iff hf hp hq (C.push V) hx hy hn).mpr hv
  let A := insertAt (r := r) (K := ℚ_[2]) (C.mark x)
  apply (finite_traceOrbit_iff_hodgeReturns hp hx V).mp
  refine finite_traceOrbit_submatrix _ (W.dyadicPi x) (V.dyadicPi x)
    (W.dyadicPi_separates x (smooth P)) (Matrix.toLin' A) (insertAt_injective _) ?_
    ((finite_traceOrbit_iff_hodgeReturns hp hx W).mpr hw)
  intro g v
  change A.mulVec _ = Matrix.mulVec _ (A.mulVec v)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,C.dyadic_mark V x g]
  change _ = ((W.dyadicPi x g) * A).mulVec v
  rw [show W = (C.push V).pullback hf from rfl,Variation.dyadicPi_pullback]
  rfl

end
end ZilberPink.RiemannCover
