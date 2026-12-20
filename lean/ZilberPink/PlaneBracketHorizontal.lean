import ZilberPink.PlaneVariationComparison
import ZilberPink.LogDegreeMaps

/-! Every single-valued horizontal solution of a Hom equation in these frames is polynomial. -/

namespace ZilberPink.Coordinates.PlaneVariation.Global

open Fuchsian Matrix Filter Metric
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

private theorem deriv_product {r s k : ℕ}
    {A : ℂ → Matrix (Fin r) (Fin s) ℂ} {B : ℂ → Matrix (Fin s) (Fin k) ℂ}
    {C : Matrix (Fin r) (Fin s) ℂ} {D : Matrix (Fin s) (Fin k) ℂ} {z : ℂ}
    (ha : HasDerivAt A C z) (hb : HasDerivAt B D z) :
    HasDerivAt (fun t => A t * B t) (C * B z + A z * D) z := by
  let L : (Fin r × Fin k → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin k) ℂ :=
    { toFun := fun v i j => v (i,j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hu : HasDerivAt (fun t (p : Fin r × Fin k) => (A t * B t) p.1 p.2)
      (fun p => (C * B z + A z * D) p.1 p.2) z := by
    refine hasDerivAt_pi.mpr fun p => ?_
    have hh (i : Fin s) : HasDerivAt (fun t => A t p.1 i * B t i p.2)
        (C p.1 i * B z i p.2 + A z p.1 i * D i p.2) z := by
      have haa := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p.1 i)).hasFDerivAt.comp_hasDerivAt z ha
      have hbb := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i p.2)).hasFDerivAt.comp_hasDerivAt z hb
      exact haa.fun_mul hbb
    simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => hh i
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z hu

variable {X : Type} [TopologicalSpace X] {n d e : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {W : Variation M e} {hf : Curve M P f}
    (F : Global V hf) (G : Global W hf) {A : ℂ → Matrix (Fin e) (Fin d) ℂ}

def bettiMap (A : ℂ → Matrix (Fin e) (Fin d) ℂ) (z : ℂ) := G.F z * A z * (F.F z)⁻¹

theorem flat_bettiMap (h : Horizontal P F.connection G.connection A) :
    FlatMap V W P f (F.bettiMap G A) := by
  intro z hz
  let K := fun t => (G.C (f z) t)⁻¹ * A t * F.C (f z) t
  have hv := (V.nativeChart_open hf (f z)).eventually_mem (show z ∈ V.nativeChart P f (f z) from ⟨hz,V.covers _⟩)
  have hw := (W.nativeChart_open hf (f z)).eventually_mem (show z ∈ W.nativeChart P f (f z) from ⟨hz,W.covers _⟩)
  have hd : ∀ᶠ t in 𝓝 z, HasDerivAt K 0 t := by
    filter_upwards [hv,hw] with t ht hs
    apply (deriv_product (deriv_product (inverse_derivative (G.equation hs) (G.C_det hs)) (h t ht.1))
      (F.equation ht)).congr_deriv
    simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,Matrix.neg_mul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.C_det hs)),Matrix.mul_one]
    abel
  obtain ⟨r,hr,hrd⟩ := Metric.mem_nhds_iff.mp hd
  have hc : ∀ᶠ t in 𝓝 z, K t = K z := by
    filter_upwards [ball_mem_nhds z hr] with t ht
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
      (fun _ hu => (hrd hu).differentiableAt.differentiableWithinAt) (fun _ hu => (hrd hu).deriv)
      ht (mem_ball_self hr)
  have he : K z = F.bettiMap G A z := by
    unfold K
    rw [F.C_self,G.C_self,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.basis z))]
    rfl
  filter_upwards [hv,hw,hc] with t ht hs hh
  rw [← he,← hh]
  change _ = ((G.F t)⁻¹ * (W.patchMatrix (f z) (f t))⁻¹)⁻¹ * A t *
    ((F.F t)⁻¹ * (V.patchMatrix (f z) (f t))⁻¹) * _
  simp only [bettiMap,Matrix.mul_inv_rev,Matrix.mul_assoc,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (W.patchMatrix_det hs.2)),
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.basis t)),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (V.patchMatrix_det ht.2)),Matrix.mul_one]

theorem map_bettiMap (z : ℂ) : F.map G (F.bettiMap G A) z = A z := by
  simp only [map,bettiMap,Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (G.basis z)),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (F.basis z)),Matrix.mul_one]

theorem polynomial_horizontal (h : Horizontal P F.connection G.connection A) :
    ∃ Q : Matrix (Fin e) (Fin d) (Polynomial ℂ), ∀ z ∉ P, Q.map (Polynomial.evalRingHom z) = A z := by
  obtain ⟨Q,hQ⟩ := F.polynomial_map G (F.flat_bettiMap G h)
  exact ⟨Q,fun z hz => (hQ z hz).trans (F.map_bettiMap G z)⟩

theorem split_horizontal (D : (V.planeAtlas hf).Splitting) (E : (W.planeAtlas hf).Splitting)
    (h : Horizontal P (connection D.frame) (connection E.frame) A) :
    ∃ Q : Matrix (Fin e) (Fin d) (Polynomial ℂ), (∀ z ∉ P, Q.map (Polynomial.evalRingHom z) = A z) ∧
      ∀ i j, Q i j ≠ 0 → ((Q i j).natDegree:ℤ) ≤ E.degree i - D.degree j := by
  obtain ⟨Q,hQ,hb⟩ := flat_map_degrees D E (flat_bettiMap D.frame E.frame h)
  exact ⟨Q,fun z hz => (hQ z hz).trans (map_bettiMap D.frame E.frame z),hb⟩

end
end ZilberPink.Coordinates.PlaneVariation.Global
