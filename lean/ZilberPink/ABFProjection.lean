import ZilberPink.AAPCoordinates
import ZilberPink.AVAdjoint
import ZilberPink.LocalLieExp

/-!
# Algebraically independent matrix entries on a group

Project the tangent at the identity to independent rows.
Exponentiation shows that the projected group contains a
neighborhood of the projected identity.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

open NormedSpace Precision Precision.Locus
open scoped Matrix.Norms.Frobenius

variable {r : ℕ} {G : Set (Mat r)}

theorem exists_free_entries (hG : RationalGroup G) :
    let h := finrank ℂ (lieSpace hG)
    ∃ i : Fin h → Fin (r*r), ∀ p : MvPolynomial (Fin h) ℂ,
      (∀ T ∈ G, eval (EndHodge.pack T ∘ i) p = 0) → p = 0 := by
  let V := lieSpace hG
  let e := (finBasis ℂ V).equivFun.symm.toContinuousLinearEquiv
  let B := V.subtypeL.comp e.toContinuousLinearMap
  let U := (EndHodge.unpackEquiv r).symm.toContinuousLinearEquiv
  let H := U.toContinuousLinearMap.comp B
  let A := LinearMap.toMatrix' H.toLinearMap
  have hi : LinearIndependent ℂ A.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro v w hw
    have hv : H v = H w := by simpa only [A,LinearMap.toMatrix'_mulVec] using hw
    exact e.injective (Subtype.ext (U.injective hv))
  obtain ⟨i,hd,_⟩ := exists_bounded_columns A hi
  let P := (selectMap i).comp U.toContinuousLinearMap
  have he (v) : (A.submatrix i id).mulVec v = P (B v) := by
    change selectMap i (A.mulVec v) = _
    rw [show A = LinearMap.toMatrix' H.toLinearMap from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  have hs : Function.Surjective (P.comp B) := by
    intro u
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)) u
    exact ⟨v,(he v).symm.trans hv⟩
  have hD : HasStrictFDerivAt exp (ContinuousLinearMap.id ℂ (Mat r)) (B 0) := by
    have h₀ : fderiv ℂ exp (0 : Mat r) = ContinuousLinearMap.id ℂ (Mat r) := hasFDerivAt_exp_zero.fderiv
    rw [map_zero,← h₀]
    exact (exp_analytic _).hasStrictFDerivAt
  have ht : HasStrictFDerivAt (P ∘ exp ∘ B) (P.comp B) 0 :=
    P.hasStrictFDerivAt.comp 0 (hD.comp 0 B.hasStrictFDerivAt)
  refine ⟨i,fun p hp => ?_⟩
  have hz : ∀ᶠ y in 𝓝 ((P ∘ exp ∘ B) 0), eval y p = 0 := by
    rw [← ht.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs),eventually_map]
    exact .of_forall fun t => hp _ (hG.exp_mem (e t).property)
  by_contra hn
  obtain ⟨_,hne,hz⟩ := ((PrimeChart.frequently_eval_ne hn _).and_eventually hz).exists
  exact hne hz

end
end ZilberPink.Coordinates.Jets
