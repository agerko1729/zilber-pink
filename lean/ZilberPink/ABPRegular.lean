import Mathlib.Topology.Baire.LocallyCompactRegular
import ZilberPink.AnalyticZeroSections
import ZilberPink.BaireRetraction
import ZilberPink.HolomorphicRetraction
import ZilberPink.ComplexGerms

/-!
# Regular points of a holomorphic zero-set germ

Parametrize the common zero set on an open neighborhood. Baire's
theorem selects a part admitting a holomorphic retraction. This
produces regular points arbitrarily close to the given point.
-/

namespace ZilberPink.ComplexGerms

open Set Filter Coordinates
open scoped Topology

variable {d : ℕ} {S : Set (Vec d)} {x : Vec d}

private theorem exists_retraction_of_parametrizations [BaireSpace S] (hne : S.Nonempty)
    (ha : AnalyticParametrizations S) :
    ∃ y ∈ S, ∃ g : Vec d → Vec d, AnalyticAt ℂ g y ∧ ∀ᶠ z in 𝓝 y, g z ∈ S ∧ (z ∈ S → g z = z) := by
  obtain ⟨C,hC,hreg,hcov⟩ := ha
  letI := hC.to_subtype
  let U : C → Set S := fun c => Subtype.val ⁻¹' (c.val.2.1 '' c.val.2.2)
  have hh : (univ : Set S) ⊆ ⋃ c, U c := by
    intro y _
    obtain ⟨c,hc,hy⟩ := mem_iUnion₂.mp (hcov y.property)
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,hy⟩
  have he : ∃ c, ¬ IsMeagre (U c) := by
    by_contra! hn
    letI := hne.to_subtype
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty ((isMeagre_iUnion hn).mono hh)
  obtain ⟨c,hc⟩ := he
  obtain ⟨ho,hf,hm⟩ := hreg c.val c.property
  apply exists_retraction_of_nonmeagre_image (p := id) continuous_id Function.injective_id ho hf hm
  rw [image_id]
  exact hc

theorem ZerosAt.mem_closure_regular (h : ZerosAt S x) (hx : x ∈ S) :
    x ∈ closure {y ∈ S | ∃ k, RegularAt S y k} := by
  classical
  obtain ⟨F,hF,he⟩ := h
  have ha : ∀ᶠ y in 𝓝 x, ∀ f : F, AnalyticAt ℂ f.val y :=
    eventually_all.mpr fun f => (hF _ f.property).eventually_analyticAt
  apply mem_closure_iff.mpr
  intro V ho hv
  obtain ⟨U,hU,hu,hxU⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hv) (ha.and he))
  let A := U ∩ S
  have he' : A = U ∩ closure S := by
    refine Subset.antisymm (inter_subset_inter_right _ subset_closure) ?_
    rintro y ⟨hy,hy'⟩
    refine ⟨hy,((hU hy).2.2).mpr fun f hf => ?_⟩
    by_contra hn
    have hne := ((hU hy).2.1 ⟨f,hf⟩).continuousAt.eventually_ne hn
    obtain ⟨z,hz,hz',hzn⟩ := ((mem_closure_iff_frequently.mp hy').and_eventually
      (inter_mem (hu.mem_nhds hy) hne)).exists
    exact hzn (((hU hz').2.2).mp hz f hf)
  haveI : BaireSpace A := by
    rw [he']
    have hh : IsGδ (U ∩ closure S) := hu.isGδ.inter isClosed_closure.isGδ
    exact hh.of_t2Space_locallyCompactSpace
  have hA : AnalyticParametrizations A := by
    have hzero : A = {y ∈ U | ∀ f : F, f.val y = 0} := by
      ext y
      refine and_congr_right fun hy => ?_
      simpa only [Subtype.forall] using (hU hy).2.2
    rw [hzero]
    exact analytic_zero_parametrizations hu (fun f _ hy => (hU hy).2.1 f)
  obtain ⟨y,hy,g,hg,hg'⟩ := exists_retraction_of_parametrizations (S := A) ⟨x,hxU,hx⟩ hA
  refine ⟨y,(hU hy.1).1,hy.2,exists_regularAt_of_retraction hy.2 hg ?_⟩
  filter_upwards [hg',hu.mem_nhds hy.1] with z hz hu'
  exact ⟨hz.1.2,fun hz' => hz.2 ⟨hu',hz'⟩⟩

end ZilberPink.ComplexGerms
