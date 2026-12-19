import ZilberPink.LegendreGraphSystem
import ZilberPink.CorrespondenceRankMatch

/-!
# Moving the center of a projective elliptic correspondence
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

namespace PlaneGraph

theorem near_matches {i j : Patch} {z : ℂ} (hi : z ∈ i.region) (hj : z ∈ j.region) :
    ∃ T : Mat 2, T.det ≠ 0 ∧ ∀ᶠ w in 𝓝 z, Matches T (j.value w) (i.value w) := by
  let e := Patch.transition i j z
  let T := (Int.castRingHom ℂ).mapMatrix (e : Patch.ZMat)
  have ht : T.det = 1 := by
    unfold T
    rw [← RingHom.map_det,show (e : Patch.ZMat).det = 1 from e.property,map_one]
  refine ⟨T,ht.symm ▸ one_ne_zero,?_⟩
  filter_upwards [i.isOpen.mem_nhds hi,j.isOpen.mem_nhds hj,Patch.near_transition hi hj] with w hw hv he
  have h := Patch.mobius hw hv
  rw [he] at h
  exact h

theorem translate (u : ℂ) {Q : ℂ → Prop} :
    (∀ᶠ t in 𝓝 u, Q t) ↔ ∀ᶠ t in 𝓝 0, Q (u+t) := by
  have ha : Tendsto (fun t : ℂ => u+t) (𝓝 0) (𝓝 u) := by
    simpa only [add_zero] using (continuous_const_add u).tendsto 0
  have hb : Tendsto (fun t : ℂ => t-u) (𝓝 u) (𝓝 0) := by
    simpa only [sub_self,id_eq,Pi.sub_apply] using (continuous_id.sub (continuous_const (y := u))).tendsto u
  exact ⟨ha.eventually,fun h => (hb.eventually h).mono fun t ht => by simpa using ht⟩

end PlaneGraph

open PlaneGraph

theorem Corresponds.near {x : ℂ} {y : ℂ → ℂ} (h : Corresponds x y)
    (hx : x ∉ twice) (hy : y 0 ∉ twice) (ha : AnalyticAt ℂ y 0) :
    ∀ᶠ u in 𝓝 0, x+u ∉ twice ∧ y u ∉ twice ∧ Corresponds (x+u) (fun t => y (u+t)) := by
  obtain ⟨T,hd,ht⟩ := h
  have hf : ∀ᶠ v in 𝓝 x, v ∉ twice ∧ v ∈ (Patch.pick x).region := by
    filter_upwards [twice.finite_toSet.isClosed.isOpen_compl.mem_nhds hx,(Patch.pick _).isOpen.mem_nhds (mem_pick hx)]
      with v hu hv
    exact ⟨hu,hv⟩
  have hg : ∀ᶠ v in 𝓝 (y 0), v ∉ twice ∧ v ∈ (Patch.pick (y 0)).region := by
    filter_upwards [twice.finite_toSet.isClosed.isOpen_compl.mem_nhds hy,(Patch.pick _).isOpen.mem_nhds (mem_pick hy)]
      with v hu hv
    exact ⟨hu,hv⟩
  filter_upwards [(translate x).mp hf,ha.continuousAt.tendsto.eventually hg,ha.eventually_analyticAt,
    ht.eventually_nhds] with u hu hv ha' hm
  obtain ⟨U,hU,h₁⟩ := near_matches hu.2 (mem_pick hu.1)
  obtain ⟨V,hV,h₂⟩ := near_matches (mem_pick hv.1) hv.2
  have he : ∀ᶠ w in 𝓝 u, Matches (V*(T*U)) ((Patch.pick (x+u)).value (x+w)) ((Patch.pick (y u)).value (y w)) := by
    filter_upwards [((continuous_const_add x).tendsto u).eventually h₁,
      ha'.continuousAt.tendsto.eventually h₂,hm] with w h₁ h₂ h₃
    exact h₂.compose (h₃.compose h₁)
  refine ⟨hu.1,hv.1,V*(T*U),?_,?_⟩
  · rw [Matrix.det_mul,Matrix.det_mul]
    exact mul_ne_zero hV (mul_ne_zero hd hU)
  simpa only [add_zero,add_assoc] using (translate u).mp he

end
end ZilberPink.Legendre
