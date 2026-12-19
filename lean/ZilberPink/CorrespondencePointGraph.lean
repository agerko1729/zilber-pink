import ZilberPink.PeriodSquareProper

/-!
# Every nonsingular rational match is on a rational period correspondence
-/

namespace ZilberPink.Legendre

open Coordinates Filter
open scoped Topology
noncomputable section

def PeriodMatch (x y : ℂ) : Prop :=
  ∃ e : RationalChange 2, Matches e.l ((Patch.pick x).value x) ((Patch.pick y).value y)

theorem Matches.denom_ne {T : Mat 2} {x y : ℂ} (h : Matches T x y) (ht : T.det ≠ 0) :
    T 1 0*x+T 1 1 ≠ 0 := by
  intro he
  unfold Matches at h
  rw [he,mul_zero] at h
  apply ht
  rw [Matrix.det_fin_two]
  linear_combination T 0 0 * he - T 1 0 * h

namespace PeriodSquare

theorem Graph.match_center {G : Graph} (hr : G.Rational) : PeriodMatch G.x (G.y 0) := by
  obtain ⟨e,he⟩ := hr
  exact ⟨e,by simpa only [add_zero] using he.self_of_nhds⟩

theorem graph_of_match {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (h : PeriodMatch x y) :
    ∃ G : Graph, G.x = x ∧ G.y 0 = y ∧ G.Rational := by
  obtain ⟨e,he⟩ := h
  let i := Patch.pick x
  let j := Patch.pick y
  have hx' : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
  have hy' : y ≠ 0 ∧ y ≠ 1 := by simpa [twice] using hy
  have hi : x ∈ i.region := Patch.covers hx'.1 hx'.2
  have hj : y ∈ j.region := Patch.covers hy'.1 hy'.2
  have hv := j.analytic_value hj
  have hd := j.deriv_value_ne hj
  obtain ⟨u,hu,h₀,ht⟩ : ∃ u : ℂ → ℂ, AnalyticAt ℂ u (j.value y) ∧ u (j.value y) = y ∧
      ∀ᶠ z in 𝓝 (j.value y), j.value (u z) = z :=
    ⟨_,hv.analyticAt_localInverse hd,(hv.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds,
      hv.hasStrictDerivAt.eventually_right_inverse hd⟩
  let s := fun t : ℂ => i.value (x+t)
  have hs : AnalyticAt ℂ s 0 :=
    (i.analytic_value hi).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)
  let a := fun l t => e.l l 0 * s t + e.l l 1
  have ha (l) : AnalyticAt ℂ (a l) 0 := (analyticAt_const.mul hs).add analyticAt_const
  have hn : a 1 0 ≠ 0 := by
    simpa only [a,s,add_zero] using he.denom_ne (Matrix.det_ne_zero_of_right_inverse e.lv)
  let w := fun t => a 0 t / a 1 t
  have hw : AnalyticAt ℂ w 0 := (ha 0).div (ha 1) hn
  have hw₀ : w 0 = j.value y := (div_eq_iff hn).mpr (by simpa only [a,s,add_zero,Matches] using he)
  let g := u ∘ w
  have hg : g 0 = y := (congrArg u hw₀).trans h₀
  let G : Graph := ⟨x,g,hx,hg.symm ▸ hy,hu.comp_of_eq hw hw₀⟩
  refine ⟨G,rfl,hg,e,?_⟩
  change ∀ᶠ t in 𝓝 0, Matches e.l (s t) ((Patch.pick (g 0)).value (g t))
  rw [hg]
  filter_upwards [(show Tendsto w _ (𝓝 (j.value y)) from hw₀ ▸ hw.continuousAt).eventually ht,
    (ha 1).continuousAt.eventually_ne hn] with t hu hn
  exact ((eq_div_iff hn).mp hu).symm

end PeriodSquare
end
end ZilberPink.Legendre
