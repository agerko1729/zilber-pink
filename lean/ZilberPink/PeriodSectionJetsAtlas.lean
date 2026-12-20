import ZilberPink.PeriodSectionJetsDegree

/-!
# Global sections with prescribed orders at infinity

In the normalized logarithmic extension, the polynomial
degree test on each column describes exactly its order
requirement in the last chart of the bundle atlas.
-/

namespace ZilberPink.Coordinates.PlaneBundle.Atlas

open Matrix Filter PlaneFlag Fuchsian.FilteredLine.SectionJets LogDegree
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} (A : Atlas r)

def Twisted (a : Fin r → ℤ) (F : ℂ → Mat r) : Prop :=
  (∀ i z, z ∈ A.U i → AnalyticAt ℂ (fun t => (A.B i t)⁻¹ * F t) z) ∧
    ∃ K : ℂ → Mat r, AnalyticAt ℂ K 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (A.B A.last t⁻¹)⁻¹ * F t⁻¹ = K t * scale a t

variable {A} (D : A.Splitting) {F : ℂ → Mat r}

theorem Splitting.polynomial_of_twisted (h : A.Twisted D.degree F) :
    ∃ Q ∈ sections D.degree, F = fun z => D.frame.F z * evaluate Q z := by
  let H := fun z => (D.frame.F z)⁻¹ * F z
  have he (z) : F z = D.frame.F z * H z :=
    (mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.frame.basis z))).symm
  have ha (z) : AnalyticAt ℂ H z := by
    obtain ⟨i,hi⟩ := A.covers z
    have hn := (A.localDet_ne_iff _ hi).mpr (D.frame.basis z)
    apply (HodgeMinors.analytic_matrix_mul ((analytic_inv_frame_at hn).comp_of_eq (D.frame.analytic i z hi) rfl)
      (h.1 i z hi)).congr
    filter_upwards [(A.opened i).eventually_mem hi] with t ht
    change ((A.B i t)⁻¹ * D.frame.F t)⁻¹ * ((A.B i t)⁻¹ * F t) = _
    have hu := isUnit_iff_ne_zero.mpr (A.basis i t ht)
    rw [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ hu,mul_assoc,mul_nonsing_inv_cancel_left _ _ hu]
  obtain ⟨L,hL,hh⟩ := h.2
  have hk := HodgeMinors.analytic_matrix_mul ((analytic_inv_frame_at D.invertible).comp D.regular.1) hL
  have hf (i j) : ∃ p : Polynomial ℂ, (fun t => H t i j) = p.eval ∧
      (p ≠ 0 → (p.natDegree:ℤ) ≤ D.degree i - D.degree j) := by
    have hr : Leading (fun t => H t i j) (D.degree j - D.degree i)
        (fun t => ((D.K t)⁻¹ * L t) i j) := by
      filter_upwards [D.scaled,hh,self_mem_nhdsWithin,
        ((analytic_det D.regular.1).continuousAt.eventually_ne D.invertible).filter_mono nhdsWithin_le_nhds]
        with t hd ht hn hu
      have hv : D.K t * diagonal (fun j => t^(D.degree j)) * H t⁻¹ =
          (1 : Mat r) * (L t * diagonal (fun j => t^(D.degree j))) := by
        rw [← hd,mul_assoc,← he,ht,one_mul]
        rfl
      simpa only [mul_one] using scaled_entry hn hu hv i j
    simpa only [neg_sub] using hr.polynomial (fun z => analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (ha z) i) j) (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hk i) j)
  choose Q hQ hq using hf
  refine ⟨Q,mem_sections.mpr hq,funext fun z => ?_⟩
  rw [he,show H z = evaluate Q z from Matrix.ext fun i j => congrFun (hQ i j) z]

theorem Splitting.twisted_of_polynomial {Q : PolMat r} (hq : Q ∈ sections D.degree) :
    A.Twisted D.degree (fun z => D.frame.F z * evaluate Q z) := by
  refine ⟨fun i z hi => ?_,?_⟩
  · simp_rw [← mul_assoc]
    exact HodgeMinors.analytic_matrix_mul (D.frame.analytic i z hi) (analytic_evaluate Q z)
  have he (i j) : PoleDegree ∅ (Q i j).eval (D.degree j - D.degree i) :=
    ⟨Q i j,by simp [Fuchsian.poles],by simpa using mem_sections.mp hq i j⟩
  choose b hb ha using fun i j => (he i j).leading
  let B : ℂ → Mat r := fun t i j => b i j t
  have hB : AnalyticAt ℂ B 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (ha i)
  refine ⟨fun t => D.K t * B t,HodgeMinors.analytic_matrix_mul D.regular.1 hB,?_⟩
  have hh := eventually_all.mpr fun i => eventually_all.mpr (hb i)
  filter_upwards [D.scaled,hh,self_mem_nhdsWithin] with t ht hk hn
  have hr : scale D.degree t * evaluate Q t⁻¹ = B t * scale D.degree t := by
    ext i j
    simp only [scale,diagonal_mul,mul_diagonal]
    change t^(D.degree i) * (Q i j).eval t⁻¹ = b i j t * t^(D.degree j)
    rw [hk i j,← mul_assoc,← zpow_add₀ (show t ≠ 0 from hn),add_sub_cancel,mul_comm]
  rw [← mul_assoc,ht,mul_assoc]
  change D.K t * (scale D.degree t * evaluate Q t⁻¹) = _
  rw [hr,mul_assoc]

theorem Splitting.twisted_iff :
    A.Twisted D.degree F ↔ ∃ Q ∈ sections D.degree, F = fun z => D.frame.F z * evaluate Q z := by
  refine ⟨D.polynomial_of_twisted,?_⟩
  rintro ⟨Q,hQ,rfl⟩
  exact D.twisted_of_polynomial hQ

end
end ZilberPink.Coordinates.PlaneBundle.Atlas
