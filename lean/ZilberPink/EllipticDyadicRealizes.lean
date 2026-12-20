import ZilberPink.EllipticDyadicCompare
import ZilberPink.EllipticMotionUpper

/-! Adapted realizations over a Legendre branch share a nonconstant projective solution germ. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Coordinates Fuchsian PlaneVariation AffineLine Legendre Legendre.ModularDescent
open FilteredLine.LineJet Matrix ProjectiveBranches Fuchsian.EllipticMotion
open scoped MatrixGroups Matrix.Norms.Frobenius

variable {P : Finset ℂ} {U : UpperCharts (model P)} {A : ℂ → Mat 2}
  {x u : ℂ} {J f : ℂ → ℂ}

def slope (f : ℂ → ℂ) (u s : ℂ) := normalized f (s-u) 1 0 / normalized f (s-u) 0 0

structure Branch (u : ℂ) (f : ℂ → ℂ) : Prop where
  value : IsAlgebraic ℚ u
  regular : AnalyticAt ℂ f 0
  off : f 0 ∉ twice
  speed : deriv jInvariant (f 0) ≠ 0
  varying : deriv f 0 ≠ 0
  inverse : ∀ᶠ t in 𝓝 0, jInvariant (f t) = u+t

namespace Branch
variable (H : Branch u f)
include H

theorem entry (i j : Fin 2) : AnalyticAt ℂ (fun t => normalized f t i j) 0 :=
  (Legendre.EllipticMotion.legendre_pair H.value H.regular H.off H.speed H.inverse 1 i j).left

theorem denominator : ∀ᶠ t in 𝓝 0, normalized f t 0 0 ≠ 0 :=
  (H.entry 0 0).continuousAt.eventually_ne (by simp [initial H.off])

theorem analytic : AnalyticAt ℂ (slope f u) u :=
  ((H.entry 1 0).div (H.entry 0 0) H.denominator.self_of_nhds).comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self _)

theorem zero : slope f u u = 0 := by simp [slope,initial H.off]

theorem moving : ∃ᶠ t in 𝓝 u, slope f u t ≠ 0 := by
  by_contra! he
  have h : (fun z => normalized f z 1 0) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(translate u).eventually he,H.denominator] with t ht hd
    rw [slope,add_sub_cancel_left,div_eq_zero_iff] at ht
    exact ht.resolve_right hd
  exact H.varying ((normalized_speed H.regular H.off).symm.trans (h.deriv_eq.trans (deriv_const ..)))

theorem realizes {C : Realization U.variation A} (h : FlatForm.Adapted C (fun _ => 1))
    (hx : x ∉ P) (hc : ContinuousAt J x) (hu : J x = u) {T : SL(2,ℤ)}
    (hv : ∀ᶠ t in 𝓝 x, CM.frac T (U.value (line P x) (line P t)) =
      (Legendre.Patch.pick (f 0)).value (f (J t-u))) : Realizes A J x (vector (slope f u)) := by
  let g := fun t => f (J (x+t) - u)
  have h₀ : g 0 = f 0 := by simp only [g,add_zero,hu,sub_self]
  have hg : ∀ᶠ t in 𝓝 0, CM.frac T (U.value (line P x) (line P (x+t))) =
      (Legendre.Patch.pick (g 0)).value (g t) := by
    rw [h₀];exact (translate x).eventually hv
  obtain ⟨W,hW,hn,hj⟩ := adapted_column h hx (h₀.symm ▸ H.off) hg
  have he : ∀ᶠ t in 𝓝 x, (W t * normalized f (J t-u)) 1 0 = 0 := by
    apply untranslate
    have hh (t) : normalized g t = normalized f (J (x+t) - u) := by
      unfold normalized PlaneGraph.along
      rw [h₀]
    exact hj.mono fun t h => by rwa [hh] at h
  have ht : Tendsto (fun t => J t-u) (𝓝 x) (𝓝 0) := by
    have hk := hc.tendsto.sub (tendsto_const_nhds (x:=u))
    rwa [hu,sub_self] at hk
  refine ⟨W,hW,hn,?_⟩
  filter_upwards [he,ht.eventually H.denominator] with t e k
  rw [mul_apply,Fin.sum_univ_two] at e
  change W t 1 0 * 1 = W t 1 1 * -(normalized f (J t-u) 1 0 / normalized f (J t-u) 0 0)
  rw [mul_one,mul_neg,←mul_div_assoc,←neg_div,eq_div_iff k]
  exact eq_neg_of_add_eq_zero_left e

end Branch

end
end ZilberPink.EllipticDyadic
