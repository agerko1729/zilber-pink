import ZilberPink.GenericRemovable
import ZilberPink.PatchProjection

/-!
# A single-valued finite analytic projection

When each nearby fiber of a Weierstrass patch has exactly
one distinct root, that root is a holomorphic germ. Near the
central parameter the roots remain close to the central root.
Apply bounded removal to the generic root product, then use
the equations of the patch to extend membership.
-/

namespace ZilberPink

open ComplexGerms Filter Set
open scoped Topology

namespace ComplexGerms

theorem ZerosAt.mem_nhds_of_generic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {S : Set E} (hs : ZerosAt S x) (hh : S ∈ generic x) : S ∈ 𝓝 x := by
  obtain ⟨F, ha, he⟩ := hs
  have hz : ∀ᶠ y in 𝓝 x, ∀ f ∈ F, f y = 0 := by
    apply (eventually_all_finset F).mpr
    intro f hf
    by_contra! hn
    have hn' : ∀ᶠ y in generic x, f y ≠ 0 := ⟨f, ha f hf, hn, .of_forall fun _ h => h⟩
    obtain ⟨y, hy, h, h'⟩ := (hn'.and ((he.filter_mono generic_le_nhds).and hh)).exists
    exact hy (h.mp h' f hf)
  exact (he.and hz).mono fun _ h => h.1.mpr h.2

end ComplexGerms

namespace Coordinates.Weierstrass.FiberPatch

variable {d k : ℕ} {x : Vec d} {w : ℂ} {S : Set (Vec d × ℂ)}
  {I : Type} {Q : Set I → Prop} (a : FiberPatch S x w I Q)

/-- Restrict a patch along a holomorphic map of parameter germs. -/
noncomputable def pullback {g : Vec k → Vec d} {y : Vec k} (hg : AnalyticAt ℂ g y) (he : g y = x) :
    FiberPatch {u : Vec k × ℂ | (g u.1, u.2) ∈ S} y w I Q where
  U := a.U
  near := a.near
  m := a.m
  c := a.c ∘ g
  r i := a.r i ∘ g
  analytic := a.analytic.comp_of_eq hg he
  center := by simp only [Function.comp_apply, he, a.center]
  tests i := (a.tests i).comp_of_eq hg he
  eq := (show Tendsto g (𝓝 y) (𝓝 x) from he ▸ hg.continuousAt.tendsto).eventually a.eq

theorem eventually_roots {U : Set ℂ} (h : U ∈ 𝓝 w) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ a.roots y, z ∈ U := by
  have ht : Tendsto (fun u : Vec d × ℂ => w + u.2) (𝓝 (x, 0)) (𝓝 w) := by
    have hc : Continuous (fun u : Vec d × ℂ => w + u.2) := continuous_const.add continuous_snd
    simpa using hc.tendsto (x, 0)
  filter_upwards [a.mem_roots, a.eq, eventually_all_roots a.analytic a.center (ht.eventually h)]
    with y hm he hy z hz
  have hr := (hm z).mp hz
  have hzero := ((he (z - w)).mp (by simpa using hr)).1
  simpa using hy (z - w) hzero

theorem single_graph [Finite I] (hs : ZerosAt S (x, w))
    (hu : ∀ᶠ y in 𝓝 x, ∃! z, (y, z) ∈ S ∧ z ∈ a.U) :
    ∃ q : Vec d → ℂ, AnalyticAt ℂ q x ∧ q x = w ∧ ∀ᶠ y in 𝓝 x, (y, q y) ∈ S := by
  classical
  let f : Vec d → ℂ := fun y => -(∏ z ∈ a.roots y, (0 - z))
  have hm : ∀ᶠ y in 𝓝 x, f y ∈ a.roots y := by
    filter_upwards [hu, a.mem_roots] with y hy he
    obtain ⟨z, hz, hun⟩ := hy
    have hr : a.roots y = {z} := by
      ext v
      rw [he, Finset.mem_singleton]
      exact ⟨hun v, fun h => h ▸ hz⟩
    simp only [f, hr, Finset.prod_singleton, zero_sub, neg_neg, Finset.mem_singleton]
  have ht : Tendsto f (𝓝 x) (𝓝 w) := by
    intro U hU
    exact (hm.and (a.eventually_roots hU)).mono fun y h => h.2 (f y) h.1
  have ha : ∀ᶠ y in generic x, AnalyticAt ℂ f y := by
    filter_upwards [a.generic_analytic] with y hy
    exact ((hy 0).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).neg
  have hb : ∀ᶠ z in 𝓝 w, ‖z‖ < ‖w‖ + 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨q, hq, he⟩ := removable ha ⟨_, (ht.eventually hb).mono fun _ h => h.le⟩
  have hc : q x = w := tendsto_nhds_unique (hq.continuousAt.tendsto.mono_left generic_le_nhds)
    ((ht.mono_left generic_le_nhds).congr' he)
  refine ⟨q, hq, hc, ?_⟩
  have hz : ZerosAt {y | (y, q y) ∈ S} x := hs.preimage (analyticAt_id.prod hq) (by simp [hc])
  apply hz.mem_nhds_of_generic
  filter_upwards [he, hm.filter_mono generic_le_nhds, a.mem_roots.filter_mono generic_le_nhds]
    with y he hm hr
  exact ((hr _).mp (he ▸ hm)).1

end Coordinates.Weierstrass.FiberPatch
end ZilberPink
