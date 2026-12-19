import ZilberPink.PeriodSquareFixed
import ZilberPink.PeriodSquareProper

/-!
# A rational elliptic correspondence through a quadratic diagonal period
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open MvPolynomial

theorem graph_of_exceptional {x : ℂ} (hx : x ∈ exceptional) :
    ∃ G : Graph, G.x = x ∧ G.y 0 = x ∧ G.Rational ∧ ¬ G.Vanishes (X 0 - X 1) := by
  have hx' : x ∉ twice := by simp [twice,hx.1,hx.2.1]
  let i := Patch.pick x
  have hi : x ∈ i.region := Patch.covers hx.1 hx.2.1
  let v := i.value
  have hv : AnalyticAt ℂ v x := i.analytic_value hi
  have hd : deriv v x ≠ 0 := i.deriv_value_ne hi
  have hp : 0 < (v x).im := i.positive_value hi
  obtain ⟨a,b,e,he,hq⟩ := fixed_matrix hp hx.2.2
  obtain ⟨u,hu,h₀,ht⟩ : ∃ u : ℂ → ℂ, AnalyticAt ℂ u (v x) ∧ u (v x) = x ∧
      ∀ᶠ z in 𝓝 (v x), v (u z) = z :=
    ⟨_,hv.analyticAt_localInverse hd,(hv.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds,
      hv.hasStrictDerivAt.eventually_right_inverse hd⟩
  let s := fun t : ℂ => v (x+t)
  have hs : AnalyticAt ℂ s 0 := hv.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)
  have hs₀ : s 0 = v x := congrArg v (add_zero x)
  have hs' : deriv s 0 ≠ 0 := by
    have hf := hv.differentiableAt.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id (0:ℂ)).const_add x) (add_zero x).symm
    change HasDerivAt s _ 0 at hf
    rwa [hf.deriv,mul_one]
  let w := fun t => ((a:ℂ)*s t+b)/(s t)
  have hn : s 0 ≠ 0 := by rw [hs₀]; exact fun h => hp.ne' (congrArg Complex.im h)
  have hw : AnalyticAt ℂ w 0 := ((analyticAt_const.mul hs).add analyticAt_const).div hs hn
  have hw₀ : w 0 = v x := by
    apply (div_eq_iff hn).mpr
    rw [hs₀,← pow_two]
    exact hq.symm
  let y := u ∘ w
  have hy : y 0 = x := (congrArg u hw₀).trans h₀
  have hf : ∀ᶠ t in 𝓝 0, (a:ℂ)*s t+b = v (y t) * s t := by
    filter_upwards [(show Tendsto w _ (𝓝 (v x)) from hw₀ ▸ hw.continuousAt).eventually ht,
      hs.continuousAt.eventually_ne hn] with t ht hn
    exact ((eq_div_iff hn).mp ht).symm
  let G : Graph := ⟨x,y,hx',hy.symm ▸ hx',hu.comp_of_eq hw hw₀⟩
  refine ⟨G,rfl,hy,⟨e,?_⟩,?_⟩
  · change ∀ᶠ t in 𝓝 0, Matches e.l (s t) ((Patch.pick (y 0)).value (y t))
    rw [hy,he]
    filter_upwards [hf] with t ht
    simpa [Matches,v,i] using ht
  intro h
  apply not_fixed_near hs hs' (hs₀.symm ▸ hp) a b
  filter_upwards [hf,h] with t ht he
  have hz : x+t = y t := by simpa [Graph.values,G,sub_eq_zero] using he
  rw [← hz] at ht
  exact (pow_two _).trans ht.symm

end PeriodSquare
end
end ZilberPink.Legendre
