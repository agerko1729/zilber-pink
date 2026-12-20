import ZilberPink.SpinRotateFixed
import ZilberPink.SpinLoopAxis

/-! The Hodge conic admits the quadratic parametrization over the complex numbers. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3} {x : ℂ} {v : ℂ → Vec 3}

theorem to_axis (hB : Polarized 0 a Q B) (hs : Shape a) (hv : AnalyticAt ℂ v x)
    (hn : v x ≠ 0) (hp : v x ∈ piece a B 1) (hm : ∀ c : ℂ, deriv v x ≠ c • v x)
    (he : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0) :
    ∃ (A : Mat 3) (u : ℂ → ℂ), A.det ≠ 0 ∧ AnalyticAt ℂ u x ∧ deriv u x ≠ 0 ∧
      ∀ᶠ t in 𝓝 x, ∃ c : ℂ, c ≠ 0 ∧ A.mulVec (v t) = c • axis (u t) := by
  obtain ⟨J⟩ := exists_indices hB hs
  obtain ⟨d,hd,hcon⟩ := J.conic_ne hB
  let p := component B J.i
  let q := component B J.j
  let r := component B J.k
  obtain ⟨hi,hj,_⟩ := J.top hB.basis hn hp
  change p (v x) ≠ 0 at hi
  change q (v x) = 0 at hj
  let A : Mat 3 := ![d⁻¹ • B⁻¹ J.k, B⁻¹ J.j, B⁻¹ J.i]
  have h₀ (w : Vec 3) : A.mulVec w 0 = d⁻¹ * r w := smul_dotProduct _ _ _
  have h₁ (w : Vec 3) : A.mulVec w 1 = q w := rfl
  have h₂ (w : Vec 3) : A.mulVec w 2 = p w := rfl
  have ha : Injective A.mulVec := by
    intro z w hw
    have hr : d⁻¹ * r z = d⁻¹ * r w := by rw [←h₀,←h₀,hw]
    exact J.ext_vec hB.basis (congrFun hw 2) (congrFun hw 1) (mul_left_cancel₀ (inv_ne_zero hd) hr)
  let u := fun t => q (v t) / p (v t)
  have hq : HasDerivAt (fun t => q (v t)) (q (deriv v x)) x :=
    q.hasFDerivAt.comp_hasDerivAt x hv.differentiableAt.hasDerivAt
  have hP : HasDerivAt (fun t => p (v t)) (p (deriv v x)) x :=
    p.hasFDerivAt.comp_hasDerivAt x hv.differentiableAt.hasDerivAt
  have hu : AnalyticAt ℂ u x := ((q.analyticAt _).comp hv).div ((p.analyticAt _).comp hv) hi
  refine ⟨A,u,((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp ha)).ne_zero,hu,?_,?_⟩
  · unfold u
    rw [(hq.fun_div hP hi).deriv,hj,zero_mul,sub_zero]
    exact div_ne_zero (mul_ne_zero (moving_middle J hB hv hn hp hm he) hi) (pow_ne_zero _ hi)
  filter_upwards [he,hP.continuousAt.eventually_ne hi] with t ht hne
  have hw : p (v t) * r (v t) = d * q (v t) ^ 2 := hcon _ ht
  refine ⟨p (v t),hne,funext fun i => ?_⟩
  fin_cases i
  · change A.mulVec (v t) 0 = p (v t) * (q (v t) / p (v t)) ^ 2
    rw [h₀]
    field_simp
    linear_combination hw
  · change A.mulVec (v t) 1 = p (v t) * (q (v t) / p (v t))
    rw [h₁,mul_div_cancel₀ _ hne]
  · change A.mulVec (v t) 2 = p (v t) * 1
    rw [h₂,mul_one]

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
