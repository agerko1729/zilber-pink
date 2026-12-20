import ZilberPink.AndreLegendre
import ZilberPink.InducedLattice

/-!
# An equation on a rational germ holds on an entire modular curve
-/

namespace ZilberPink.Legendre.Andre

open Filter Set Coordinates UpperCharts AffineLine PeriodSquare CM AtInfinity
open scoped Topology
noncomputable section

def j (z : ℂ) := Delta.J z + 768

def singular : Set ℂ := j '' {z | 0 < z.im ∧ QuadraticSlope z}

theorem singular_eq : singular = jInvariant '' exceptional := jInvariant_exceptional.symm

def ContainsSpecial (P : Bivar) : Prop :=
  (∃ c ∈ singular, ∀ y : ℂ, value P c y = 0) ∨
  (∃ c ∈ singular, ∀ x : ℂ, value P x c = 0) ∨
  ∃ A : MatZ, 0 < A.det ∧ ∀ z : ℂ, 0 < z.im → value P (j z) (j (frac A z)) = 0

def js (z : Plane) : ℂ × ℂ := (jInvariant (coord z.fst),jInvariant (coord z.snd))

theorem js_surjective : Function.Surjective js := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha,hb,hc⟩ := exists_jInvariant x
  obtain ⟨b,hd,he,hf⟩ := exists_jInvariant y
  exact ⟨⟨of a (by simp [twice,ha,hb]),of b (by simp [twice,hd,he])⟩,Prod.ext hc hf⟩

theorem contains_of_graph {G : Graph} (hr : G.Rational) {P : Bivar}
    (hP : ∀ x ∈ G.hull, value P (js x).1 (js x).2 = 0) : ContainsSpecial P := by
  obtain ⟨e,he⟩ := hr
  let i := Patch.pick G.x
  let l := Patch.pick (G.y 0)
  have hi : G.x ∈ i.region := A.charts.covers G.center
  have hl : G.y 0 ∈ l.region := B.charts.covers G.center
  obtain ⟨d,H,hd,hH⟩ := e.exists_integral_multiple
  have hn : H.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [hH]
    refine smul_ne_zero (Int.cast_ne_zero.mpr hd) fun h => ?_
    have ht := e.lv
    rw [h,zero_mul] at ht
    exact zero_ne_one ht
  have ht : ∀ᶠ t in 𝓝 0, Matches (H.map (Int.castRingHom ℂ)) (i.value (G.x+t)) (l.value (G.y t)) := by
    rw [hH]
    exact he.mono fun _ h => h.scaled _
  have hm : 0 < H.det := IsogenyHeight.det_pos_of_match hn (i.positive_value hi) (l.positive_value hl)
    (by simpa only [add_zero] using ht.self_of_nhds)
  let F := fun z : ℂ => value P (j z) (j (frac H z))
  have hF : AnalyticOnNhd ℂ F {z | 0 < z.im} := fun z hz =>
    Schneider.analyticAt_value ((Delta.modular_J.analytic z hz).add analyticAt_const)
      (((Delta.modular_J.analytic _ (frac_pos hm hz)).comp (analytic_frac hm hz)).add analyticAt_const) P
  have hf : map (fun t : ℂ => G.x+t) (𝓝 0) = 𝓝 G.x := by
    have ha : AnalyticAt ℂ (fun t : ℂ => G.x+t) 0 := analyticAt_const.add analyticAt_id
    have hu := ((hasDerivAt_id' (0:ℂ)).const_add G.x).deriv
    simpa only [add_zero] using ha.hasStrictDerivAt.map_nhds_eq (hu.trans_ne one_ne_zero)
  have hh : F =ᶠ[𝓝 (i.value G.x)] (fun _ => 0) := by
    change ∀ᶠ z in 𝓝 (i.value G.x), F z = 0
    rw [← (i.analytic_value hi).hasStrictDerivAt.map_nhds_eq (i.deriv_value_ne hi),eventually_map,
      ← hf,eventually_map]
    have hv : Tendsto (fun t : ℂ => G.x+t) (𝓝 0) (𝓝 G.x) := hf.le
    filter_upwards [ht,G.lands,G.near_pt,hv.eventually (i.isOpen.mem_nhds hi),
      G.analytic.continuousAt.eventually (l.isOpen.mem_nhds hl)] with t ht hu hp hi hl
    unfold F
    rw [(frac_eq_iff_matches hm (i.positive_value hi)).mpr ht,j,j,Delta.J_patch i hi,Delta.J_patch l hl,
      ← hp.1,← hp.2]
    exact hP _ hu
  exact .inr (.inr ⟨H,hm,fun z hz => hF.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_halfSpace_im_gt 0).isPreconnected (i.positive_value hi) hh hz⟩)

theorem contains_of_curve {C : Subvariety Plane} (hc : SpecialCurve C) {P : Bivar}
    (hP : ∀ x ∈ (C : Set Plane), value P (js x).1 (js x).2 = 0) : ContainsSpecial P := by
  rcases hc with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨G,hr,rfl⟩
  · refine .inl ⟨jInvariant (coord x),singular_eq.symm ▸ mem_image_of_mem _ hx,fun y => ?_⟩
    obtain ⟨u,hu,hv,rfl⟩ := exists_jInvariant y
    exact hP ⟨x,of u (by simp [twice,hu,hv])⟩ ⟨rfl,mem_univ _⟩
  · refine .inr (.inl ⟨jInvariant (coord x),singular_eq.symm ▸ mem_image_of_mem _ hx,fun y => ?_⟩)
    obtain ⟨u,hu,hv,rfl⟩ := exists_jInvariant y
    exact hP ⟨of u (by simp [twice,hu,hv]),x⟩ ⟨mem_univ _,rfl⟩
  exact contains_of_graph hr hP

end
end ZilberPink.Legendre.Andre
