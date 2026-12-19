import ZilberPink.ABLBasis
import ZilberPink.ABLRelations
import ZilberPink.ABFGroup

/-!
# Rank bound without full monodromy

For any subgroup landing in the dyadic points of a rational
group, the rank of its lattice of polynomial functions is
bounded by the complex dimension on the group. Equality
requires further information.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open Set Module MvPolynomial Coordinates Coordinates.Jets
noncomputable section

variable {Γ : Type} [Group Γ] {r : ℕ} (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]) (d : ℕ)
    {G : Set (Mat r)}

theorem finrank_le_groupPolynomials (hG : RationalGroup G)
    (hτ : ∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] G) :
    finrank ℤ_[2] (lattice τ d) ≤ finrank ℂ (groupPolynomials G d) := by
  obtain ⟨v,hv,hl⟩ := exists_monomials τ d
  let p := fun i => monomial (v i) (1 : ℚ)
  let F := fun i (B : G) => eval₂ (algebraMap ℚ ℂ) (coordinates B.val) (p i)
  have hi : LinearIndependent ℂ F := RationalLocus.independent_of_samples p G hG _ hτ hl
  have hm (i) : F i ∈ groupPolynomials G d := by
    let q := monomial (v i) (1 : ℂ)
    refine ⟨rename finProdFinEquiv q,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans (hv i))),funext fun B => ?_⟩
    have he : EndHodge.pack B.val ∘ finProdFinEquiv = coordinates B.val :=
      funext fun j => EndHodge.pack_index _ j.1 j.2
    unfold F p q
    rw [evaluateOn_apply,eval_rename,he,← eval_map,map_monomial,map_one (algebraMap ℚ ℂ)]
  have hle : Submodule.span ℂ (range F) ≤ groupPolynomials G d := Submodule.span_le.mpr (range_subset_iff.mpr hm)
  simpa only [finrank_span_eq_card hi,Fintype.card_fin] using Submodule.finrank_mono hle

end
end ZilberPink.DyadicOrbit.MatrixRows
