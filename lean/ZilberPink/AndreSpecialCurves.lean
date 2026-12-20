import ZilberPink.CorrespondencePointClassification
import ZilberPink.PeriodSquareArithmetic
import ZilberPink.LegendreModularOrbits
import ZilberPink.IsogenyHeightClass
import ZilberPink.EllipticFactorSum

/-!
# Infinitely many CM pairs on a special curve of the Legendre square
-/

namespace ZilberPink.Legendre.PeriodSquare

open Coordinates UpperCharts AffineLine Filter Set
open scoped Topology
noncomputable section

private theorem quadratic_dense : Dense {t : ℂ | QuadraticSlope t} := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hU
  let f : ℝ × ℝ → ℂ := fun t => (t.1 : ℂ) + (t.2 : ℂ) * Complex.I
  have hf : Continuous f := by unfold f; fun_prop
  have hx : f (x.re,x.im) = x := Complex.re_add_im x
  have hv : f ⁻¹' U ∈ 𝓝 (x.re,x.im) := hf.continuousAt.preimage_mem_nhds (by rwa [hx])
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  obtain ⟨⟨p,q⟩,hpq⟩ := (hd.prodMap hd).mem_nhds hv
  refine ⟨(p:ℂ)+(q:ℂ)*Complex.I,by simpa [f] using hpq,2*p,-(p^2+q^2),?_⟩
  push_cast
  linear_combination (q:ℂ)^2*Complex.I_sq

private theorem infinite_of_quadratic {X : Type*} {S : Set X} (g : X → ℂ)
    {f : ℂ → ℂ} {z : ℂ} (hm : map f (𝓝 z) = 𝓝 (f z))
    (h : ∀ᶠ t in 𝓝 z, QuadraticSlope (f t) → f t ∈ g '' S) : S.Infinite := by
  intro hs
  have he : ∀ᶠ y in 𝓝 (f z), QuadraticSlope y → y ∈ g '' S := by
    rw [← hm,eventually_map]
    exact h
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp he
  obtain ⟨a,ha,ha'⟩ := ((hs.image g).countable.dense_compl ℂ).exists_mem_open ho ⟨_,hz⟩
  obtain ⟨b,hb,hb'⟩ := quadratic_dense.exists_mem_open (ho.sdiff (hs.image g).isClosed) ⟨a,ha',ha⟩
  exact hb'.2 (hU hb'.1 hb)

private theorem exceptional_of_patch {x : ℂ} {i : Patch} (hx : x ∉ twice) (h : x ∈ i.region)
    (hq : QuadraticSlope (i.value x)) : x ∈ exceptional := by
  have he : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
  exact (exceptional_iff_singular_modulus he.1 he.2).mpr
    ⟨_,i.positive_value h,hq,(Delta.J_patch i h).symm⟩

theorem infinite_CM_parameters : {x : Space twice | coord x ∈ exceptional}.Infinite := by
  let i := Patch.pick (2:ℂ)
  have hi : (2:ℂ) ∈ i.region := Patch.covers (by norm_num) (by norm_num)
  refine infinite_of_quadratic (fun x : Space twice => i.value (coord x))
    ((i.analytic_value hi).hasStrictDerivAt.map_nhds_eq (i.deriv_value_ne hi)) ?_
  filter_upwards [i.isOpen.mem_nhds hi,eventually_ne_nhds (by norm_num : (2:ℂ) ≠ 0),
    eventually_ne_nhds (by norm_num : (2:ℂ) ≠ 1)] with t ht ht' ht'' hq
  have h : t ∉ twice := by simpa [twice] using And.intro ht' ht''
  exact ⟨of t h,exceptional_of_patch h ht hq,rfl⟩

theorem Graph.infinite_CM {G : Graph} (hr : G.Rational) :
    ((G.variety : Set Plane) ∩ simultaneous).Infinite := by
  obtain ⟨e,he⟩ := hr
  let i := Patch.pick G.x
  let j := Patch.pick (G.y 0)
  let f : ℂ → ℂ := fun t => G.x+t
  have hi : G.x ∈ i.region := A.charts.covers G.center
  have hj : G.y 0 ∈ j.region := B.charts.covers G.center
  have ht : map f (𝓝 0) = 𝓝 G.x := by
    have ha : AnalyticAt ℂ f 0 := analyticAt_const.add analyticAt_id
    have hd : deriv f 0 ≠ 0 := by rw [((hasDerivAt_id' (0:ℂ)).const_add G.x).deriv]; exact one_ne_zero
    simpa only [f,add_zero] using ha.hasStrictDerivAt.map_nhds_eq hd
  have hm : map (i.value ∘ f) (𝓝 0) = 𝓝 ((i.value ∘ f) 0) := by
    rw [← Filter.map_map,ht,Function.comp_apply,show f 0 = G.x from add_zero _]
    exact (i.analytic_value hi).hasStrictDerivAt.map_nhds_eq (i.deriv_value_ne hi)
  refine infinite_of_quadratic (fun z : Plane => i.value (coord z.fst)) hm ?_
  have h₁ : ∀ᶠ t in 𝓝 0, f t ∈ i.region := (show Tendsto f (𝓝 0) (𝓝 G.x) from ht.le).eventually (i.isOpen.mem_nhds hi)
  filter_upwards [he,G.lands,G.near_pt,h₁,G.analytic.continuousAt.eventually (j.isOpen.mem_nhds hj)]
    with t het hl hp h₁ h₂ hq
  have hq' : QuadraticSlope (j.value (G.y t)) := by
    let P := (Factors.Decomposition.single (I:=Unit) (i.positive_value h₁)).plus
      (Factors.Decomposition.single (I:=Unit) (j.positive_value h₂))
    by_contra hn
    exact P.related_active (i:=Sum.inr ()) (j:=Sum.inl ()) hn ⟨e,het⟩ hq
  refine ⟨G.pt t,⟨hl,?_,?_⟩,congrArg i.value hp.1⟩
  · rw [hp.1]
    exact exceptional_of_patch (hp.1 ▸ coord_notMem _) h₁ hq
  rw [hp.2]
  exact exceptional_of_patch (hp.2 ▸ coord_notMem _) h₂ hq'

theorem SpecialCurve.infinite_CM {C : Subvariety Plane} (h : SpecialCurve C) :
    ((C : Set Plane) ∩ simultaneous).Infinite := by
  rcases h with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨G,hr,rfl⟩
  · intro hf
    apply infinite_CM_parameters
    exact (hf.image (fun z => z.snd)).subset fun y hy => ⟨⟨x,y⟩,⟨⟨rfl,mem_univ _⟩,hx,hy⟩,rfl⟩
  · intro hf
    apply infinite_CM_parameters
    exact (hf.image (fun z => z.fst)).subset fun y hy => ⟨⟨y,x⟩,⟨⟨mem_univ _,rfl⟩,hy,hx⟩,rfl⟩
  exact Graph.infinite_CM hr

end
end ZilberPink.Legendre.PeriodSquare
