import ZilberPink.PlaneComparisonBound
import ZilberPink.GaugePolynomialBounds

/-!
# Degree cost of changing the comparison frame
-/

namespace ZilberPink.Fuchsian.FilteredLine

open Matrix Coordinates PlaneFlag
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A B : ℂ → Mat r} {Q : PolMat r} {b c : ℕ}

theorem ComparisonBound.of_polynomial_gauge (ha : ComparisonBound P A b)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (h : Horizontal P B A (evaluate Q))
    (hq : DegreeLE Q c) (hn : ∀ z, (evaluate Q z).det ≠ 0) :
    ComparisonBound P B (b + (r+1)*c) := by
  intro σ F hf
  let R := mapPol σ Q
  have hg : Horizontal P (conjugate σ B) (conjugate σ A) (evaluate R) := by
    rw [show evaluate R = conjugate σ (evaluate Q) from eval_mapPol σ Q]
    exact h.conjugated (regular_polynomial Q) hp σ
  have hr : ∀ z, (evaluate R z).det ≠ 0 := by
    intro z
    rw [show evaluate R = conjugate σ (evaluate Q) from eval_mapPol σ Q,conjugate,← RingHom.map_det]
    exact (map_ne_zero σ.toRingHom).mpr (hn _)
  have hi := h.inverse (fun z _ => hn z)
  let G := fun z => evaluate R z * F z * (evaluate Q z)⁻¹
  have hh : Horizontal P A (conjugate σ A) G := fun z hz =>
    between_mul (between_mul (hg z hz) (hf z hz)) (hi z hz)
  obtain ⟨K,hk,he⟩ := ha σ G hh
  obtain ⟨T,ht,hu⟩ := (map_degree σ hq).inverse hr
  refine ⟨T*K*Q,((ht.mul hk).mul hq).mono (le_of_eq (by ring)),fun z hz => ?_⟩
  rw [evaluate_mul,evaluate_mul,hu,← he z hz]
  change F z = (evaluate R z)⁻¹ * (evaluate R z * F z * (evaluate Q z)⁻¹) * evaluate Q z
  simp only [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn z)),mul_one,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hr z))]

end
end ZilberPink.Fuchsian.FilteredLine

namespace ZilberPink.Coordinates.PlaneVariation.Global

open Matrix Fuchsian Fuchsian.FilteredLine PlaneFlag
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r c : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M r} {hf : Curve M P f}

theorem horizontal_reframe (F : Global V hf) (Q : PolMat r) (hn : ∀ z, (evaluate Q z).det ≠ 0) :
    Horizontal P (F.reframe Q hn).connection F.connection (evaluate Q) := by
  intro z hz
  apply (hasDerivAt_evaluate Q z).congr_deriv
  rw [F.reframe_connection Q hn hz,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hn z)),sub_sub_cancel]

theorem comparison_reframe (D : (V.planeAtlas hf).Splitting) (hp : ∀ z ∈ P, IsAlgebraic ℚ z)
    {Q : PolMat r} (hq : DegreeLE Q c) (hn : ∀ z, (evaluate Q z).det ≠ 0) :
    ComparisonBound P (reframe D.frame Q hn).connection (2*r*(3*P.card+2) + (r+1)*c) := by
  have ha : ComparisonBound P (connection D.frame) (2*r*(3*P.card+2)) := by
    intro σ H hH
    obtain ⟨K,he,hk⟩ := bounded_horizontal_conjugate D hp σ hH
    exact ⟨K,hk,fun z hz => (he z hz).symm⟩
  exact ha.of_polynomial_gauge hp (horizontal_reframe D.frame Q hn) hq hn

end
end ZilberPink.Coordinates.PlaneVariation.Global
