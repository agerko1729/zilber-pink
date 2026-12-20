import ZilberPink.SpinRotateFixed

/-! An immersed null line gives a holomorphic inverse coordinate on the conic. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Rotation

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3} {x : ℂ} {v : ℂ → Vec 3}

theorem exists_coordinate (hB : Polarized 0 a Q B) (hs : Shape a) (hv : AnalyticAt ℂ v x)
    (hn : v x ≠ 0) (hp : v x ∈ piece a B 1) (hm : ∀ c : ℂ, deriv v x ≠ c • v x)
    (he : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0) :
    ∃ K : Vec 3 → ℂ, AnalyticAt ℂ K (v x) ∧ K (v x) = x ∧
      (∀ᶠ w in 𝓝 (v x), pairing Q w w = 0 → ∃ c : ℂ, w = c • v (K w)) ∧
      (∀ᶠ z : ℂ × Vec 3 in 𝓝 (x,v x), ∀ c : ℂ, z.2 = c • v z.1 → K z.2 = z.1) := by
  obtain ⟨J⟩ := exists_indices hB hs
  let p := component B J.i
  let q := component B J.j
  obtain ⟨hi,hj,_⟩ := J.top hB.basis hn hp
  change p (v x) ≠ 0 at hi
  change q (v x) = 0 at hj
  let F := fun z : ℂ × Vec 3 => p z.2 * q (v z.1) - q z.2 * p (v z.1)
  have hv' : AnalyticAt ℂ (fun z : ℂ × Vec 3 => v z.1) (x,v x) := hv.comp analyticAt_fst
  have ha : AnalyticAt ℂ F (x,v x) :=
    (((p.analyticAt _).comp analyticAt_snd).mul ((q.analyticAt _).comp hv')).sub
      (((q.analyticAt _).comp analyticAt_snd).mul ((p.analyticAt _).comp hv'))
  have hd : HasDerivAt (fun t => F (t,v x)) (p (v x) * q (deriv v x)) x := by
    simpa only [F,hj,zero_mul,sub_zero,Function.comp_apply] using
      (q.hasFDerivAt.comp_hasDerivAt x hv.differentiableAt.hasDerivAt).const_mul (p (v x))
  have hdc := mul_ne_zero hi (moving_middle J hB hv hn hp hm he)
  obtain ⟨K,hK,h₀,hf⟩ := analytic_simple_root ha (by simp [F,hj]) hd hdc
  have ht : Tendsto K (𝓝 (v x)) (𝓝 x) := by simpa only [h₀] using hK.continuousAt.tendsto
  refine ⟨K,hK,h₀,?_,?_⟩
  · have hh := ht.prodMk_nhds (tendsto_id : Tendsto id (𝓝 (v x)) (𝓝 (v x)))
    filter_upwards [ht.eventually he,hh.eventually hf,p.continuous.continuousAt.eventually_ne hi,
      ht.eventually (((p.analyticAt _).comp hv).continuousAt.eventually_ne hi)] with w hq hF h₁ h₂
    exact fun hw => same_ray J hB hw hq h₁ h₂ (sub_eq_zero.mp (hF.mpr rfl))
  filter_upwards [hf] with z hz
  intro c hc
  symm
  apply hz.mp
  dsimp only [F]
  rw [hc,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end
end ZilberPink.Fuchsian.SpinSquare
