import ZilberPink.PlaneVariationPolynomial
import ZilberPink.PlaneVariationConnection
import ZilberPink.ACXRealization

/-! A flat isomorphism is unimodular in logarithmic global frames. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d e : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} {P : Finset ℂ} {V : Variation M d} {W : Variation M e} {hf : Curve M P f}
    {A : ℂ → Matrix (Fin e) (Fin d) ℂ} {B : ℂ → Matrix (Fin d) (Fin e) ℂ}

theorem FlatMap.inverse (h : FlatMap V W P f A) (hB : ∀ z ∉ P, B z * A z = 1 ∧ A z * B z = 1) :
    FlatMap W V P f B := by
  intro z hz
  filter_upwards [h z hz,P.finite_toSet.isClosed.isOpen_compl.eventually_mem hz] with t ht hn
  calc
    _ = B z * (A z * V.patchMatrix (f z) (f t)) * B t := by
      rw [← Matrix.mul_assoc,(hB z hz).1,Matrix.one_mul]
    _ = _ := by rw [← ht,Matrix.mul_assoc,Matrix.mul_assoc,(hB t hn).2,Matrix.mul_one]

namespace Global

variable (F : Global V hf) (G : Global W hf)

theorem map_inverse (z : ℂ) (h : B z * A z = 1) : G.map F B z * F.map G A z = 1 := by
  simp only [map,Matrix.mul_assoc,(G.F z).mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr (G.basis z))]
  rw [← Matrix.mul_assoc (B z),h,Matrix.one_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (F.basis z))]

private theorem polynomial_eq_one (L : Matrix (Fin d) (Fin d) (Polynomial ℂ))
    (h : ∀ z ∉ P, L.map (Polynomial.evalRingHom z) = 1) : L = 1 := by
  apply Matrix.ext
  intro i j
  by_contra hn
  apply P.finite_toSet.infinite_compl
  apply (Polynomial.finite_setOf_isRoot (sub_ne_zero.mpr hn)).subset
  intro z hz
  change (L i j - (1 : Matrix (Fin d) (Fin d) (Polynomial ℂ)) i j).eval z = 0
  have he : L.map (Polynomial.evalRingHom z) = (1 : Matrix (Fin d) (Fin d) (Polynomial ℂ)).map (Polynomial.evalRingHom z) := by
    rw [h z hz]
    simp
  rw [Polynomial.eval_sub,sub_eq_zero]
  exact congrArg (fun T : Mat d => T i j) he

theorem polynomial_isomorphism (h : FlatMap V W P f A)
    (hB : ∀ z ∉ P, B z * A z = 1 ∧ A z * B z = 1) :
    ∃ (L : Matrix (Fin e) (Fin d) (Polynomial ℂ)) (R : Matrix (Fin d) (Fin e) (Polynomial ℂ)),
      R * L = 1 ∧ L * R = 1 ∧ ∀ z ∉ P,
        L.map (Polynomial.evalRingHom z) = F.map G A z ∧ R.map (Polynomial.evalRingHom z) = G.map F B z := by
  obtain ⟨L,hL⟩ := F.polynomial_map G h
  obtain ⟨R,hR⟩ := G.polynomial_map F (h.inverse hB)
  refine ⟨L,R,polynomial_eq_one (P := P) _ ?_,polynomial_eq_one (P := P) _ ?_,fun z hz => ⟨hL z hz,hR z hz⟩⟩
  · intro z hz
    rw [Matrix.map_mul,hL z hz,hR z hz,F.map_inverse G z (hB z hz).1]
  intro z hz
  rw [Matrix.map_mul,hL z hz,hR z hz,G.map_inverse F z (hB z hz).2]

variable {V₁ : Variation (AffineLine.model P) d} {W₁ : Variation (AffineLine.model P) e}
    (D : Global V₁ (line_curve P)) (E : Global W₁ (line_curve P))
    (J : AffineLine.Space P → Vec d ≃ₗ[ℂ] Vec e)

theorem realization_gauge {z : ℂ} (hz : z ∉ P) :
    D.realization.gauge E.realization J z = D.map E (fun t => LinearMap.toMatrix' (J (line P t)).toLinearMap) z := by
  have h := D.realization.gauge_coord E.realization J (line P z)
  rw [coord_line hz] at h
  change _ = E.C (line P z) z * _ * (D.C (line P z) z)⁻¹ at h
  rw [h,E.C_self,D.C_self,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.basis z))]
  rfl

theorem realization_polynomial_gauge (hJ : V₁.RationalFiltered W₁ J) :
    ∃ (L : Matrix (Fin e) (Fin d) (Polynomial ℂ)) (R : Matrix (Fin d) (Fin e) (Polynomial ℂ)),
      R * L = 1 ∧ L * R = 1 ∧ ∀ z ∉ P,
        L.map (Polynomial.evalRingHom z) = D.realization.gauge E.realization J z ∧
        R.map (Polynomial.evalRingHom z) = E.realization.gauge D.realization (fun x => (J x).symm) z := by
  let a := fun t => LinearMap.toMatrix' (J (line P t)).toLinearMap
  let b := fun t => LinearMap.toMatrix' (J (line P t)).symm.toLinearMap
  have hb (z) (_ : z ∉ P) : b z * a z = 1 ∧ a z * b z = 1 := by
    constructor <;> apply Matrix.ext_iff_mulVec.mpr <;> intro v <;>
      simp only [← mulVec_mulVec,a,b,LinearMap.toMatrix'_mulVec,one_mulVec]
    · exact (J _).symm_apply_apply _
    exact (J _).apply_symm_apply _
  obtain ⟨L,R,hl,hr,he⟩ := D.polynomial_isomorphism E (flatMap_of_rationalFiltered (line_curve P) J hJ) hb
  refine ⟨L,R,hl,hr,fun z hz => ?_⟩
  rw [D.realization_gauge _ _ hz,E.realization_gauge _ _ hz]
  exact he z hz

end Global
end
end ZilberPink.Coordinates.PlaneVariation
