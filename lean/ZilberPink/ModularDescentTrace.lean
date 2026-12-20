import ZilberPink.ModularDescentWitness
import ZilberPink.ModularDescentIsometry
import ZilberPink.ReturnTraceDichotomy

/-!
# Arithmeticity of rank-two connections from projective Taylor coefficients
-/

namespace ZilberPink.Fuchsian.ProjectiveWitness

open Coordinates Infinitesimal FilteredLine LineJet Matrix Filter PathCover ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {A : ℂ → Mat 2} {x : ℂ} (H : ProjectiveWitness A x)

def ratio (t : ℂ) := H.F (t-x) 1 0 / H.F (t-x) 0 0

theorem ratio_zero : H.ratio x = 0 := by simp [ratio,H.initial]

private theorem analytic (i j : Fin 2) : AnalyticAt ℂ (fun t => H.F t i j) 0 :=
  (H.rationalJets 1 i j).left

private theorem denominator : ∀ᶠ t in 𝓝 0, H.F t 0 0 ≠ 0 :=
  (H.analytic 0 0).continuousAt.eventually_ne (by simp [H.initial])

theorem ratio_analytic : AnalyticAt ℂ H.ratio x :=
  ((H.analytic 1 0).div (H.analytic 0 0) H.denominator.self_of_nhds).comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self x)

theorem ratio_moving : ∃ᶠ t in 𝓝 x, H.ratio t ≠ 0 := by
  by_contra! he
  have h : (fun z => H.F z 1 0) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(translate x).eventually he,H.denominator] with t ht hd
    rw [ratio,add_sub_cancel_left,div_eq_zero_iff] at ht
    exact ht.resolve_right hd
  exact H.moving (h.deriv_eq.trans (deriv_const ..))

theorem lower {U : ℂ → Mat 2} (h : ∀ᶠ t in 𝓝 0, (U (x+t) * H.F t) 1 0 = 0) :
    ∀ᶠ t in 𝓝 x, U t 1 0 = -(U t 1 1 * H.ratio t) := by
  apply untranslate
  filter_upwards [h,H.denominator] with t ht hd
  rw [mul_apply,Fin.sum_univ_two] at ht
  rw [ratio,add_sub_cancel_left,← mul_div_assoc,← neg_div,eq_div_iff hd]
  exact eq_neg_of_add_eq_zero_left ht

variable {V : Variation (AffineLine.model P) 2} {z : punctured P}

theorem arithmetic (H : ProjectiveWitness A z.val) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (C : Realization V A) (ha : LogarithmicEnds P A) (hx : IsAlgebraic ℚ z.val) :
    ArithmeticConnection V := by
  obtain ⟨S,_,hs⟩ := exists_generating_loops P z
  apply (iff_bounded_short hp C ha hs hx).mpr
  intro γ _
  refine ⟨‖(returnMatrix A γ (H.U z.val)).trace‖,fun σ => ?_⟩
  have hA : AnalyticOnNhd ℂ A (punctured P) := fun _ ht => C.analytic_connection ht
  have hB := conjugate_analytic hp C ha σ
  obtain ⟨W,hW,hd,he⟩ := H.conjugate_solution hp (C.regular_of_logarithmicEnds ha) z.property hx σ
  have hi := FlatForm.form_det C z.property
  have hj : (conjugate σ (FlatForm.form C) z.val).det ≠ 0 := by
    rw [conjugate,ArithmeticAut.fix σ.symm hx,← RingHom.map_det]
    exact (map_ne_zero σ).mpr hi
  rw [← return_trace hB hd γ]
  exact (projective_trace_norm hA hB γ H.linear hW H.invertible hd
    (FlatForm.return_det_norm hA (FlatForm.horizontal C) hi H.invertible γ)
    (FlatForm.return_det_norm hB (FlatForm.conjugate_form C hp ha σ) hj hd γ)
    H.ratio_analytic.continuousAt H.ratio_zero H.ratio_moving (H.lower H.upper) (H.lower he)).le

end
end ZilberPink.Fuchsian.ProjectiveWitness
