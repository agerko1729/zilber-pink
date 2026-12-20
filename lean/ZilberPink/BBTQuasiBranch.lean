import ZilberPink.BBTLegendreParameter
import ZilberPink.TranslatedInverse

/-!
# The two possible branch values of the modular invariant
-/

namespace ZilberPink.Legendre.Modular

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts DomainQuotient
open scoped Matrix.Norms.Elementwise

theorem deriv_jInvariant_ne {x : ℂ} (hx : x ≠ 0) (hx' : x ≠ 1)
    (h₀ : jInvariant x ≠ 0) (h₁ : jInvariant x ≠ 1728) : deriv jInvariant x ≠ 0 := by
  let v := (x-2)*(2*x-1)*(x+1)
  have hr : 1-x+x^2 ≠ 0 := by
    intro h
    apply h₀
    simp [jInvariant,h]
  have hd : x^2 * (1-x)^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (sub_ne_zero.mpr hx'.symm))
  have hv : v ≠ 0 := by
    intro h
    apply h₁
    apply (div_eq_iff hd).mpr
    have he : 256*(1-x+x^2)^3 = 1728*(x^2*(1-x)^2) + 64*v^2 := by unfold v; ring
    simpa [h] using he
  have he : Translates.off x x = x*(x-1)*(1-x+x^2)^2*v := by
    unfold Translates.off v
    ring
  rw [(Translates.diff hx hx').2,he]
  exact div_ne_zero (mul_ne_zero (by norm_num)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr hx')) (pow_ne_zero _ hr)) hv))
      (pow_ne_zero _ hd)

theorem deriv_J_ne {z : ℂ} (hz : 0 < z.im) (h₀ : Delta.J z + 768 ≠ 0)
    (h₁ : Delta.J z + 768 ≠ 1728) : deriv Delta.J z ≠ 0 := by
  obtain ⟨x,hx,hx',g,rfl⟩ := Delta.exists_period hz
  let i := Patch.pick x
  have hi := Patch.covers hx hx'
  have ha : AnalyticAt ℂ (CM.frac g ∘ i.value) x :=
    (CM.analytic_frac (by rw [g.property]; norm_num) (i.positive_value hi)).comp (i.analytic_value hi)
  have he (t : ℂ) (ht : t ∈ i.region) :
      Delta.J (CM.frac g (i.value t)) + 768 = jInvariant t := by
    rw [Delta.modular_J.frac g (i.positive_value ht),Delta.J_patch i ht]
  have hj := ((Delta.modular_J.analytic _ hz).differentiableAt.hasDerivAt.comp x
    ha.differentiableAt.hasDerivAt).add_const 768
  have hd := hj.congr_of_eventuallyEq (show jInvariant =ᶠ[𝓝 x] _ from
    (i.isOpen.eventually_mem hi).mono fun t ht => (he t ht).symm)
  intro h
  exact deriv_jInvariant_ne hx hx' ((he x hi) ▸ h₀) ((he x hi) ▸ h₁)
    (hd.deriv.trans (by rw [h,zero_mul]))

end
end ZilberPink.Legendre.Modular
