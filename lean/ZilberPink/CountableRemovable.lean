import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Countable exceptional sets in one complex variable

Take the limit from the complement wherever that limit exists.
If the resulting extension fails to be holomorphic anywhere,
its failure set is relatively closed and countable. Baire's
theorem gives an isolated failure, removable by boundedness.
-/

namespace ZilberPink.ComplexGerms

open Set Filter
open scoped Topology

private theorem isolated_of_countable {S : Set ℂ} (hs : IsGδ S) (hc : S.Countable)
    (hn : S.Nonempty) : ∃ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → y = x := by
  letI := hc.to_subtype
  letI := hn.to_subtype
  letI := hs.of_t2Space_locallyCompactSpace
  have hu : (⋃ x : S, {x}) = (univ : Set S) := by ext; simp
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_singleton) hu
  have he : y = x := mem_singleton_iff.mp (interior_subset hy)
  subst y
  have hx : {x} ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hy
  rw [nhds_subtype] at hx
  obtain ⟨U, hU, he⟩ := mem_comap.mp hx
  refine ⟨x.val, x.property, ?_⟩
  filter_upwards [hU] with y hy hs
  exact congrArg Subtype.val (show (⟨y, hs⟩ : S) = x from he hy)

/-- Analyticity in the ambient plane at every ordinary point
and boundedness there suffice. -/
theorem removable_countable {U E : Set ℂ} {f : ℂ → ℂ} {C : ℝ}
    (ho : IsOpen U) (hc : E.Countable) (ha : AnalyticOnNhd ℂ f (U \ E))
    (hb : ∀ z ∈ U \ E, ‖f z‖ ≤ C) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ ∀ z, ContinuousAt f z → g z = f z := by
  classical
  have hd : Dense Eᶜ := hc.dense_compl ℝ
  let g := fun z => limUnder (𝓝[Eᶜ] z) f
  have he (z) (F : ℂ → ℂ) (hF : ContinuousAt F z) (hfg : F =ᶠ[𝓝[Eᶜ] z] f) :
      g z = F z := by
    letI := mem_closure_iff_nhdsWithin_neBot.mp (hd z)
    exact (hF.continuousWithinAt.tendsto.congr' hfg).limUnder_eq
  have hgf : EqOn g f (U \ E) := fun z hz => he z f (ha z hz).continuousAt .rfl
  refine ⟨g, ?_, fun z hz => he z f hz .rfl⟩
  let S := U ∩ {z | AnalyticAt ℂ g z}ᶜ
  have hS : IsGδ S := ho.isGδ.inter (isOpen_analyticAt ℂ g).isClosed_compl.isGδ
  have hs : S ⊆ E := by
    intro z hz
    by_contra hn
    have hf := ha z ⟨hz.1, hn⟩
    exact hz.2 (hf.congr (hf.eventually_analyticAt.mono fun w hw => (he w f hw.continuousAt .rfl).symm))
  have hbound (z) (hz : z ∈ U) (hg : AnalyticAt ℂ g z) : ‖g z‖ ≤ C := by
    letI := mem_closure_iff_nhdsWithin_neBot.mp (hd z)
    apply le_of_tendsto (hg.continuousAt.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := Eᶜ)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz), self_mem_nhdsWithin] with w hw he
    rw [hgf ⟨hw, he⟩]
    exact hb w ⟨hw, he⟩
  intro z hz
  by_contra hn
  obtain ⟨x, hx, hi⟩ := isolated_of_countable hS (hc.mono hs) ⟨z, hz, hn⟩
  let W := {y ∈ U | y ∈ S → y = x}
  have hW : W ∈ 𝓝 x := inter_mem (ho.mem_nhds hx.1) hi
  have hw (y) (hy : y ∈ W \ {x}) : AnalyticAt ℂ g y := by
    by_contra h
    exact hy.2 (hy.1.2 ⟨hy.1.1, h⟩)
  have hd' : DifferentiableOn ℂ g (W \ {x}) :=
    fun y hy => (hw y hy).differentiableAt.differentiableWithinAt
  have hb' : BddAbove ((norm ∘ g) '' (W \ {x})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hbound y hy.1.1 (hw y hy)
  let F := Function.update g x (limUnder (𝓝[≠] x) g)
  have hF : AnalyticAt ℂ F x :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove hW hd' hb').analyticAt hW
  have hfx : g x = F x := by
    apply he x F hF.continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx.1), self_mem_nhdsWithin] with y hy hy'
    have hne : y ≠ x := fun he => hy' (he.symm ▸ hs hx)
    simpa [F, hne] using hgf ⟨hy, hy'⟩
  apply hx.2
  refine hF.congr (.of_forall fun y => ?_)
  by_cases hy : y = x
  · exact hy ▸ hfx.symm
  · simp [F, hy]

end ZilberPink.ComplexGerms
