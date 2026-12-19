import ZilberPink.AmplifyGeneral
import ZilberPink.AmplifyMaps

/-!
# Arbitrarily large orbit-dimension drops at a prescribed line coordinate
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open PrimeChart
noncomputable section

/-- The open has rational equations. The constant elliptic parameters may be complex. -/
theorem exists_amplification (w : Vec 1) (n : ℕ) :
    ∃ (q : RationalPolynomial 1) (hq : q ≠ 0) (hw : w ∈ region (rationalMap 1 q))
      (W : WeightedVariation (obj (rationalMap 1 q) (rationalMap_ne hq)).M 1),
      (n:ℤ) ≤ W.V.data.a (whole (obj (rationalMap 1 q) (rationalMap_ne hq)).X) -
        W.V.pointOrbitRank (into (rationalMap 1 q) ⟨w,hw⟩) := by
  obtain ⟨b,hw⟩ := Amplify.exists_offset n w
  have hq : Amplify.cut b n ≠ 0 := fun h => hw (by rw [h,map_zero,map_zero])
  refine ⟨_,hq,hw,?_⟩
  exact Legendre.Factors.exists_amplification_of_separation (D:=Amplify.base b hq)
    (Amplify.regular b hq) (Amplify.nonconstant b hq) (Amplify.separate b hq) (into _ ⟨w,hw⟩)

end
end ZilberPink.Coordinates.AffinePrincipal
