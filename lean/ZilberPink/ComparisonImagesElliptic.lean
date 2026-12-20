import ZilberPink.ComparisonImagesDetection
import ZilberPink.ComparisonImagesPowers
import ZilberPink.ComparisonImagesConclusion
import ZilberPink.IsogenyHeightCube
import ZilberPink.DyadicIndexConclusion

/-!
# Arithmetic comparison on powers of arbitrary elliptic sums

The full height comparison test on the Legendre cube is equivalent
to the polynomial determinant bound. It implies height comparison
on the powers of every integral elliptic sum over a stable base.
Measured interior patches and escaping sectors remain separate.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Factors ModelObj Set
noncomputable section

variable {I : Type} [Finite I] (D B : ModelObj) (hD : D.M.StableOverAlgebraics)
    (hB : B.M.StableOverAlgebraics) {W : WeightedVariation B.M 1} {Q : Matrix (Fin W.r) (Fin W.r) ℚ}

include hD hB in
theorem heightComparison_power (U : I → UpperCharts B.M)
    (hU : ∀ x, MarkedBlocks W.V Q x (fun i => (U i).value x x)) (h : DeterminantBound) (k : ℕ) :
    (D.joint B W k).V.HasHeightComparison := by
  obtain ⟨R,hR⟩ := marked_power D B U hU k
  apply (D.joint B W k).V.hasHeightComparison_iff_marked_height.mpr
  exact polynomialMarkedHeight_of_determinants (D.power B k).smooth (D.power_stable B hD hB k)
    (D.joint B W k).weight (externalCharts D B U k) hR h

theorem determinantBound_iff_cube_comparison : DeterminantBound ↔ cubic.V.HasHeightComparison := by
  constructor
  · intro h
    have he : usual.variation.IsElliptic := ⟨rfl,Equiv.refl _,rfl⟩
    obtain ⟨Q,U,hU⟩ := elliptic_marked_blocks he line.smooth
    exact heightComparison_power origin line origin_stable stable_line (W:=standard) (fun _ : Unit => U) hU h 3
  intro h
  obtain ⟨d,hd⟩ := h.localGroup.polynomial cube.smooth
  exact determinantBound_of_cube ⟨d,fun x _ hx => hd (cube.M.pointsOf (fun _ => x) 0) hx⟩

variable {s : ℕ} {V : Fin s → Variation B.M 2} (h : ∀ i, (V i).IsElliptic)

include hD hB in
theorem ellipticSum_heightComparison_power (hb : DeterminantBound) (k : ℕ) :
    (D.joint B (ellipticSum h) k).V.HasHeightComparison := by
  obtain ⟨Q,U,hU⟩ := sum_marked_blocks h B.smooth
  exact heightComparison_power D B hD hB U hU hb k

include hB in
theorem ellipticSum_comparedPowers (hc : cubic.V.HasHeightComparison)
    (he : ∀ k, let S := origin.power B k
      let W := (origin.joint B (ellipticSum h) k).V
      W.MeasuredPatches ∧ (¬S.M.ClassicallyCompact → S.SectorComparison W univ)) :
    B.ComparedPowers (ellipticSum h) :=
  fun k => ⟨ellipticSum_heightComparison_power origin B origin_stable hB h
    (determinantBound_iff_cube_comparison.mpr hc) k,he k⟩

include hB in
theorem ellipticSum_full_representation_bases {r : ℕ} {A : Variation B.M r}
    (ha : (ellipticSum h).V.LocalLinearLieImage A) (z : B.X) {K : Set B.M.Points} (hk : IsCompact K) :
    ∃ N : ℕ → ℕ → ℕ, ∀ Z : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) →
      (ellipticSum h).V.data.p Z = (ellipticSum h).V.data.a Z → (K ∩ B.M.value ⁻¹' (Z : Set B.X)).Nonempty →
      ∀ v ∈ (Z : Set B.X), A.dimPointLie v = A.data.g Z →
        A.MarkedBasisBound (A.Q z) v (fun m k => (2+B.M.chartCost Z)^N m k) := by
  obtain ⟨_,_,d,hd⟩ := ellipticSum_full_bases h B.smooth hB
  let T := {Z : Subvariety B.X | Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) ∧
    (ellipticSum h).V.data.p Z = (ellipticSum h).V.data.a Z}
  have hT : ∀ Z ∈ T, (ellipticSum h).V.intrinsicHeight Z ≤ (2+B.M.chartCost Z)^d :=
    fun Z hZ => (hd Z hZ.1 hZ.2).1
  obtain ⟨N,hN⟩ := ha.arithmetic_bases B.smooth z hk hT
  exact ⟨N,fun Z h₁ h₂ => hN Z ⟨h₁,h₂⟩⟩

end
end ZilberPink.Legendre.IsogenyHeight
