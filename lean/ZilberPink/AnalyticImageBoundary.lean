import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.DiscreteSubset
import ZilberPink.AnalyticZeroSections

/-!
# Boundaries and images of holomorphic maps

A meagre analytic image meets a generic translated complex line
in a countable set. Varying the imaginary part on that line
gives a real segment missing the image. This prevents such
images from separating two open parts of a convex set.
-/

namespace ZilberPink.Coordinates

open Set Filter Function TopologicalSpace
open scoped Topology

variable {k d : ℕ} {S A U : Set (Vec k)} {W : Set (Vec d)} {F : Vec d → Vec k}

/-- On each complex line a thin image either contains a relative
open set or meets the line in at most countably many parameters. -/
structure ThinImage (S : Set (Vec k)) : Prop where
  meagre : IsMeagre S
  countable : ∀ x v : Vec k, interior {t : ℂ | x + t • v ∈ S} = ∅ →
    {t : ℂ | x + t • v ∈ S}.Countable

namespace ThinImage

theorem iUnion {ι : Type*} [Countable ι] {S : ι → Set (Vec k)} (h : ∀ i, ThinImage (S i)) :
    ThinImage (⋃ i, S i) := by
  refine ⟨isMeagre_iUnion (fun i => (h i).meagre), fun x v he => ?_⟩
  let L := fun t : ℂ => x + t • v
  change (L ⁻¹' ⋃ i, S i).Countable
  rw [preimage_iUnion]
  apply countable_iUnion
  intro i
  apply (h i).countable
  exact subset_empty_iff.mp ((interior_mono (preimage_mono (subset_iUnion S i))).trans he.subset)

theorem biUnion {ι : Type*} {I : Set ι} {S : ι → Set (Vec k)} (hc : I.Countable)
    (h : ∀ i ∈ I, ThinImage (S i)) : ThinImage (⋃ i ∈ I, S i) := by
  letI := hc.to_subtype
  rw [biUnion_eq_iUnion]
  exact iUnion (fun i : I => h i.val i.property)

end ThinImage

private theorem countable_of_isolated {C : Set ℂ}
    (h : ∀ t ∈ C, ∀ᶠ z in 𝓝[≠] t, z ∉ C) : C.Countable := by
  letI : DiscreteTopology C := by
    refine discreteTopology_subtype_iff'.mpr fun t ht => ?_
    obtain ⟨O, hs, ho, ht'⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h t ht))
    refine ⟨O, ho, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨ht', ht⟩)⟩
    rintro z ⟨hz, hc⟩
    by_contra he
    exact hs hz he hc
  exact separableSpace_iff_countable.mp inferInstance

theorem thinImage_of_analytic (ho : IsOpen W) (ha : AnalyticOnNhd ℂ F W)
    (hr : ∀ x ∈ W, ¬ Surjective (fderiv ℂ F x)) : ThinImage (F '' W) := by
  have h := analytic_sectionCover ho ha
  constructor
  · by_contra hm
    obtain ⟨y, g, hg, he⟩ := h.exists_section_of_nonmeagre hm
    have hw := he.self_of_nhds.1
    have he' : F ∘ g =ᶠ[𝓝 y] id := he.mono (fun _ ht => ht.2)
    have hd := he'.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_id, fderiv_comp y (ha _ hw).differentiableAt hg.differentiableAt] at hd
    exact hr _ hw (fun v => ⟨fderiv ℂ g y v, congrArg (fun T : Vec k →L[ℂ] Vec k => T v) hd⟩)
  · intro x v he
    let L := fun t : ℂ => x + t • v
    have hL (z) : AnalyticAt ℂ L z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    obtain ⟨C, hc, hC, hcov⟩ := h
    have hm (c) (hcm : c ∈ C) : (L ⁻¹' c.2).Countable := by
      obtain ⟨_, hg, hw, hf⟩ := hC c hcm
      apply countable_of_isolated
      intro t ht
      have hv := (hg _ ht).comp (hL t)
      have hb := ((ha _ (hw ht)).comp_of_eq hv rfl).sub (hL t)
      rcases hb.eventually_eq_zero_or_eventually_ne_zero with hz | hz
      · have h' : t ∈ interior {z : ℂ | x + z • v ∈ F '' W} := by
          apply mem_interior_iff_mem_nhds.mpr
          filter_upwards [hz, hv.continuousAt (ho.mem_nhds (hw ht))] with z h₁ h₂
          exact ⟨c.1 (L z), h₂, sub_eq_zero.mp h₁⟩
        rw [he] at h'
        exact h'.elim
      · filter_upwards [hz] with z hh hmem
        exact hh (sub_eq_zero.mpr (hf _ hmem))
    apply (hc.biUnion hm).mono
    intro t ht
    obtain ⟨c, hcm, hct⟩ := mem_iUnion₂.mp (hcov ht)
    exact mem_iUnion₂.mpr ⟨c, hcm, hct⟩

theorem ThinImage.exists_segment (hs : ThinImage S) {P Q : Set (Vec k)}
    (hp : IsOpen P) (hp' : P.Nonempty) (hq : IsOpen Q) (hq' : Q.Nonempty) :
    ∃ x ∈ P, ∃ y ∈ Q, Disjoint (segment ℝ x y) S := by
  obtain ⟨p, hp'⟩ := hp'
  obtain ⟨q, hq'⟩ := hq'
  let v := q - p
  let O := P ∩ (· + v) ⁻¹' Q
  have ho : IsOpen O := hp.inter (hq.preimage (continuous_id.add continuous_const))
  have hn : O.Nonempty := ⟨p, hp', by simpa [v] using hq'⟩
  obtain ⟨D, hc, hd⟩ := exists_countable_dense ℂ
  let T := ⋃ t ∈ D, (· + t • v) ⁻¹' S
  have hm : IsMeagre T := isMeagre_biUnion hc fun t _ =>
    hs.meagre.preimage_of_isOpenMap (Homeomorph.addRight (t • v)).continuous
      (Homeomorph.addRight (t • v)).isOpenMap
  obtain ⟨x, hx, hx'⟩ := not_subset.mp (fun h => not_isMeagre_of_isOpen ho hn (hm.mono h))
  let L := fun t : ℂ => x + t • v
  have hL : (L ⁻¹' S).Countable := by
    apply hs.countable
    apply not_nonempty_iff_eq_empty.mp
    intro h
    obtain ⟨t, ht, ht'⟩ := hd.exists_mem_open isOpen_interior h
    have hz := interior_subset ht'
    exact hx' (mem_iUnion₂.mpr ⟨t, ht, hz⟩)
  let g := fun b : ℝ => L ((b : ℂ) * Complex.I)
  have hg : Continuous g := continuous_const.add ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)
  have hg' : (g ⁻¹' O).Nonempty := ⟨0, by simpa [g, L] using hx⟩
  obtain ⟨b, hb, hb'⟩ := ((hL.image Complex.im).dense_compl ℝ).exists_mem_open (ho.preimage hg) hg'
  refine ⟨g b, hb'.1, g b + v, hb'.2, Set.disjoint_left.mpr ?_⟩
  rw [segment_eq_image']
  rintro _ ⟨t, _, rfl⟩ ht
  refine hb ⟨(b : ℂ) * Complex.I + (t : ℂ), ?_, by simp⟩
  change L ((b : ℂ) * Complex.I + (t : ℂ)) ∈ S
  have he : (t : ℂ) • v = t • v := IsScalarTower.algebraMap_smul ℂ t v
  change g b + t • (g b + v - g b) ∈ S at ht
  rw [add_sub_cancel_left] at ht
  simpa only [L, g, add_smul, he, add_assoc] using ht

/-- A relatively closed subset with interior fills an open convex
set if the relative boundary is covered by a thin image. -/
theorem eq_of_thin_boundary (hc : Convex ℝ U) (hA : A ⊆ U) (ho : IsOpen (U \ A))
    (hn : (interior A).Nonempty) (hT : ThinImage S) (hsub : A \ interior A ⊆ S) : A = U := by
  apply Subset.antisymm hA
  by_contra h
  obtain ⟨y, hy, hy'⟩ := not_subset.mp h
  obtain ⟨p, hp, q, hq, hd⟩ := hT.exists_segment isOpen_interior hn ho ⟨y, hy, hy'⟩
  have hs : segment ℝ p q ⊆ interior A ∪ (U \ A) := by
    intro z hz
    by_cases he : z ∈ A
    · left
      by_contra hh
      exact Set.disjoint_left.mp hd hz (hsub ⟨he, hh⟩)
    · exact Or.inr ⟨hc.segment_subset (hA (interior_subset hp)) hq.1 hz, he⟩
  obtain ⟨z, _, hz, hz'⟩ := (convex_segment p q).isPreconnected _ _ isOpen_interior ho hs
    ⟨p, left_mem_segment _ _ _, hp⟩ ⟨q, right_mem_segment _ _ _, hq⟩
  exact hz'.2 (interior_subset hz)

end ZilberPink.Coordinates
