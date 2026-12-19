import ZilberPink.PointRealizationBaire
import ZilberPink.SPPower
import ZilberPink.TRFrozen
import ZilberPink.PeriodRationalGeneric

/-!
# Pointwise comparison with variations on other bases

No map between the bases is part of the comparison. The
points of the target may be chosen independently.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set Function
noncomputable section

variable {A B : ModelObj} {w : ℤ} (V : WeightedVariation A.M w) (W : WeightedVariation B.M w)

def externalPair : WeightedVariation (A.product B).M w :=
  (pullback (A.M.regular_fst B.M) V).plus (pullback (A.M.regular_snd B.M) W)

/-- Adjoining this source fiber does not increase the target orbit dimension. -/
def OrbitMatch (x : A.X) (y : B.X) : Prop :=
  (V.externalPair W).V.pointOrbitRank ⟨x,y⟩ = W.V.pointOrbitRank y

def matchedPoints : Set A.X := {x | ∃ y, V.OrbitMatch W x y}

theorem openOrbitBound_of_matches (h : W.V.FiniteOptima)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W)) : V.V.OpenOrbitBound := by
  let C := A.product B
  let hf : C.M.RegularInCharts A.M ProjectiveModel.Product.fst := A.M.regular_fst B.M
  let hg : C.M.RegularInCharts B.M ProjectiveModel.Product.snd := A.M.regular_snd B.M
  let P := pullback hf V
  let Q := pullback hg W
  have hp : (V.externalPair W).V.LocalHodgeRepresentation (V.V.pullback hf) :=
    (P.V.directSum_quotient_left Q.V (P.weight.trans Q.weight.symm)).representation
  have hq : (V.externalPair W).V.LocalHodgeRepresentation (W.V.pullback hg) :=
    (P.V.directSum_quotient_right Q.V (P.weight.trans Q.weight.symm)).representation
  apply Variation.openOrbitBound_of_pointwise (B := C) hf (h.regular_pullback hg B.smooth) hp hq
  intro hm
  apply hn
  apply hm.mono
  rintro v ⟨y,hy⟩
  exact ⟨⟨A.M.value v,y⟩,hy,rfl⟩

theorem openOrbitBound_of_countable_matches {I : Type*} [Countable I]
    (D : I → ModelObj) (U : ∀ i, WeightedVariation (D i).M w) (h : ∀ i, (U i).V.FiniteOptima)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' (⋃ i, V.matchedPoints (U i)))) : V.V.OpenOrbitBound := by
  by_contra! hh
  apply hn
  rw [preimage_iUnion]
  exact isMeagre_iUnion fun i => by_contra fun hi => hh (V.openOrbitBound_of_matches (U i) (h i) hi)

theorem nonmeagre_matches_of_forall (h : ∀ x, ∃ y, V.OrbitMatch W x y) :
    ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W) := by
  letI := A.M.locallyCompactSpace_points
  letI : Nonempty A.M.Points := Nonempty.map A.M.point inferInstance
  rw [show V.matchedPoints W = univ from eq_univ_of_forall h,preimage_univ]
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty

end
end ZilberPink.Coordinates.WeightedVariation
