import ZilberPink.AtypicalLocus
import ZilberPink.ABZAdjoint

/-!
# Conditional implications for the atypical Hodge locus

The power premise in the first theorem includes arithmetic
finiteness on the realizing systems. The second instead asks
for a loop comparison, height estimates, arithmetic jet
measurements and sector data. Neither existence theorem is
available in general. Both retain noncompact geometry.
-/

namespace ZilberPink.Coordinates

theorem atypicalLocus_of_adjointPowers (hr : AdjointPowerRealizations) (hg : NoncompactGeometry) :
    AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_adjointPowers hr hg).atypicalLocus

theorem atypicalLocus_of_measuredLoops
    (hr : RealizesMoving (fun B W => B.MeasuredPowers W)) (hg : NoncompactGeometry) :
    AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_measuredLoops hr hg).atypicalLocus

end ZilberPink.Coordinates
