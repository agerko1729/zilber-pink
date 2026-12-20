import ZilberPink.EllipticModularLifts
import ZilberPink.LegendreReciprocalIdentity
import ZilberPink.PlaneVariationAtlas

/-!
# Local Legendre coordinates for integral half-plane charts
-/

namespace ZilberPink.Legendre.ModularDescent

open Coordinates PlaneVariation AffineLine Filter Set Function
open scoped Topology MatrixGroups
noncomputable section

theorem local_parameter {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z) (hp : 0 < (f z).im) :
    ∃ (A : SL(2,ℤ)) (i : Patch) (g : ℂ → ℂ), AnalyticAt ℂ g z ∧ g z ∈ i.region ∧ i = Patch.pick (g z) ∧
      ∀ᶠ t in 𝓝 z, CM.frac A (f t) = i.value (g t) ∧ Delta.J (f t) + 768 = jInvariant (g t) := by
  obtain ⟨x,hx,hx',B,hB⟩ := Delta.exists_period hp
  let i := Patch.pick x
  have hi : x ∈ i.region := Patch.covers hx hx'
  let A := B⁻¹
  have hd (T : SL(2,ℤ)) : 0 < (T : CM.MatZ).det := T.property.symm ▸ zero_lt_one
  let v := CM.frac A ∘ f
  have hv : AnalyticAt ℂ v z := (CM.analytic_frac (hd A) hp).comp ha
  have he : v z = i.value x := by
    unfold v A
    rw [comp_apply,← hB,← CM.frac_mul _ (hd B) (i.positive_value hi),← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel]
    simp [CM.frac,CM.row,i]
  have h := i.analytic_value hi
  have hn := i.deriv_value_ne hi
  obtain ⟨u,hu,h₀,ht⟩ : ∃ u : ℂ → ℂ, AnalyticAt ℂ u (i.value x) ∧ u (i.value x) = x ∧
      ∀ᶠ w in 𝓝 (i.value x), i.value (u w) = w :=
    ⟨_,h.analyticAt_localInverse hn,(h.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds,
      h.hasStrictDerivAt.eventually_right_inverse hn⟩
  let g := u ∘ v
  have hg : AnalyticAt ℂ g z := hu.comp_of_eq hv he
  have hg₀ : g z = x := (congrArg u he).trans h₀
  have hg' : g z ∈ i.region := hg₀.symm ▸ hi
  refine ⟨A,i,g,hg,hg',by rw [hg₀],?_⟩
  rw [← he] at ht
  filter_upwards [hv.continuousAt.eventually ht,hg.continuousAt.eventually (i.isOpen.eventually_mem hg'),
    (Complex.continuous_im.continuousAt.comp ha.continuousAt).eventually_const_lt hp] with t hv' hg'' hp'
  change i.value (g t) = CM.frac A (f t) at hv'
  exact ⟨hv'.symm,by rw [← Delta.J_patch i hg'',hv',Delta.modular_J.frac A hp']⟩

variable {P : Finset ℂ} (U : UpperCharts (model P))

def modularFunction : ℂ → ℂ := U.jValue ∘ PlaneVariation.line P

theorem analytic_slope {z : ℂ} (hz : z ∉ P) (i : Space P) (hi : PlaneVariation.line P z ∈ U.patch i) :
    AnalyticAt ℂ (U.value i ∘ PlaneVariation.line P) z := by
  let c := fun (t : ℂ) (_ : Fin 1) => t - z
  have hc : AnalyticAt ℂ c z := analyticAt_pi_iff.mpr fun _ => analyticAt_id.sub analyticAt_const
  have h := U.analytic i 1 _ (line_curve P z hz).plot (by simpa using hi)
  have he := h.comp_of_eq hc (show c z = 0 from funext fun _ => sub_self z)
  simpa [comp_def,c] using he

theorem line_parameter {z : ℂ} (hz : z ∉ P) :
    ∃ (A : SL(2,ℤ)) (i : Patch) (g : ℂ → ℂ), AnalyticAt ℂ g z ∧ g z ∈ i.region ∧ i = Patch.pick (g z) ∧
      ∀ᶠ t in 𝓝 z, CM.frac A (U.value (line P z) (line P t)) = i.value (g t) ∧
        modularFunction U t = jInvariant (g t) := by
  let y := line P z
  obtain ⟨A,i,g,hg,hi,hp',he⟩ := local_parameter (analytic_slope U hz y (U.covers y)) (U.pos _ _ (U.covers y))
  refine ⟨A,i,g,hg,hi,hp',?_⟩
  have hp := ((model P).eventually_point_iff y (fun x => (model P).value x ∈ U.patch y)).mpr (U.openPatch _ _ (U.covers y))
  filter_upwards [he,(line_curve P z hz).continuousAt.eventually hp] with t ht hp'
  exact ⟨ht.1,(U.jValue_patch hp').trans ht.2⟩

end
end ZilberPink.Legendre.ModularDescent
