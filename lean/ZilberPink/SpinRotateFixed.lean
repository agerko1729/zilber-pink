import ZilberPink.SpinRotateConic
import ZilberPink.SpinRotateIsometry
import ZilberPink.ImplicitRoot

/-! A moving null line persists as a fixed line of every nearby isometry when the two leading eigenvalues differ. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3}
    (J : Indices a) (hB : Polarized 0 a Q B)
include hB

theorem same_ray {u v : Vec 3} (hu : pairing Q u u = 0) (hv : pairing Q v v = 0)
    (hn : component B J.i u ≠ 0) (hm : component B J.i v ≠ 0)
    (he : component B J.i u * component B J.j v = component B J.j u * component B J.i v) :
    ∃ c : ℂ, u = c • v := by
  let c := component B J.i u / component B J.i v
  have hi : component B J.i u = c * component B J.i v := (div_mul_cancel₀ _ hm).symm
  have hj : component B J.j u = c * component B J.j v := by
    rw [hi,mul_right_comm] at he
    exact (mul_right_cancel₀ hm he).symm
  obtain ⟨d,hd⟩ := J.conic hB
  have hk : component B J.k u = c * component B J.k v := by
    apply mul_left_cancel₀ hn
    rw [hd u hu,hj,hi]
    linear_combination -c^2 * hd v hv
  refine ⟨c,J.ext_vec hB.basis ?_ ?_ ?_⟩
  · simpa only [map_smul,smul_eq_mul] using hi
  · simpa only [map_smul,smul_eq_mul] using hj
  · simpa only [map_smul,smul_eq_mul] using hk

variable {x : ℂ} {v : ℂ → Vec 3} (hv : AnalyticAt ℂ v x) (hn : v x ≠ 0)
    (hp : v x ∈ piece a B 1) (hm : ∀ c : ℂ, deriv v x ≠ c • v x)
    (he : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0)
include hv hn hp hm he

theorem moving_middle : component B J.j (deriv v x) ≠ 0 := by
  obtain ⟨hi,hj,hk⟩ := J.top hB.basis hn hp
  obtain ⟨c,hc⟩ := J.conic hB
  have hd (i : Fin 3) : HasDerivAt (fun t => component B i (v t)) (component B i (deriv v x)) x :=
    (component B i).hasFDerivAt.comp_hasDerivAt x hv.differentiableAt.hasDerivAt
  have hh : (fun t => component B J.i (v t) * component B J.k (v t)) =ᶠ[𝓝 x]
      (fun t => c * component B J.j (v t)^2) := he.mono fun t ht => hc _ ht
  have h₀ := hh.deriv_eq
  rw [((hd J.i).fun_mul (hd J.k)).deriv,(((hd J.j).fun_pow 2).const_mul c).deriv,hj,hk] at h₀
  have h' : component B J.k (deriv v x) = 0 := by simpa [hi] using h₀
  intro h
  apply hm (component B J.i (deriv v x) / component B J.i (v x))
  apply J.ext_vec hB.basis
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hi]
  · rw [map_smul,h,hj,smul_zero]
  · rw [map_smul,h',hk,smul_zero]

theorem near_fixed {U : Set ℂ} (hU : U ∈ 𝓝 x) {A : Mat 3} {s : ℂ}
    (hs : s ≠ 0) (hs' : s ≠ 1)
    (hi : ∀ u, component B J.i (A.mulVec u) = s * component B J.i u)
    (hj : ∀ u, component B J.j (A.mulVec u) = component B J.j u) :
    ∀ᶠ T in 𝓝 A, ∀ g : RationalChange 3, Isom Q g → g.l = T → Fix v U g := by
  let p := component B J.i
  let q := component B J.j
  obtain ⟨hu,hw,_⟩ := J.top hB.basis hn hp
  change p (v x) ≠ 0 at hu
  change q (v x) = 0 at hw
  let F := fun t : ℂ × Mat 3 => t.2.mulVec (v t.1)
  let H := fun t : ℂ × Mat 3 => p (F t) * q (v t.1) - q (F t) * p (v t.1)
  have ha : AnalyticAt ℂ (fun t : ℂ × Mat 3 => v t.1) (x,A) := hv.comp analyticAt_fst
  have hf : AnalyticAt ℂ F (x,A) := by
    refine AnalyticAt.pi fun i => ?_
    change AnalyticAt ℂ (fun t : ℂ × Mat 3 => ∑ j, t.2 i j * v t.1 j) (x,A)
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    exact (((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).analyticAt A).comp
      analyticAt_snd).fun_mul (analyticAt_pi_iff.mp ha j)
  have hH : AnalyticAt ℂ H (x,A) :=
    (((p.analyticAt _).comp hf).mul ((q.analyticAt _).comp ha)).sub
      (((q.analyticAt _).comp hf).mul ((p.analyticAt _).comp ha))
  have hEq (t : ℂ) : H (t,A) = (s-1) * (p (v t) * q (v t)) := by
    dsimp only [H,F,p,q]
    rw [hi,hj]
    ring
  have hd : HasDerivAt (fun t => H (t,A)) ((s-1) * (p (v x) * q (deriv v x))) x := by
    have h₁ := p.hasFDerivAt.comp_hasDerivAt x hv.differentiableAt.hasDerivAt
    have h₂ := q.hasFDerivAt.comp_hasDerivAt x hv.differentiableAt.hasDerivAt
    simpa only [hEq,Function.comp_apply,hw,mul_zero,zero_add] using ((h₁.fun_mul h₂).const_mul (s-1))
  have hd' := mul_ne_zero (sub_ne_zero.mpr hs') (mul_ne_zero hu (moving_middle J hB hv hn hp hm he))
  obtain ⟨f,hf',h₀,ht⟩ := analytic_simple_root hH (by rw [hEq,hw,mul_zero,mul_zero]) hd hd'
  have hlim : Tendsto f (𝓝 A) (𝓝 x) := h₀ ▸ hf'.continuousAt.tendsto
  have hh := hlim.prodMk_nhds (tendsto_id : Tendsto id (𝓝 A) (𝓝 A))
  have hl₁ : p (F (x,A)) ≠ 0 := by
    change component B J.i (A.mulVec (v x)) ≠ 0
    rw [hi]
    exact mul_ne_zero hs hu
  filter_upwards [hlim.eventually hU,hlim.eventually he,hh.eventually ht,
    hh.eventually (((p.analyticAt _).comp hf).continuousAt.eventually_ne hl₁),
    hlim.eventually (((p.analyticAt _).comp hv).continuousAt.eventually_ne hu)] with T hU' hq hT h₁ h₂
  rintro g hg rfl
  exact ⟨f g.l,hU',same_ray J hB ((hg _ _).trans hq) hq h₁ h₂ (sub_eq_zero.mp (hT.mpr rfl))⟩

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
