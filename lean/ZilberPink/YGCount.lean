import ZilberPink.YGMeasure
import Mathlib.Data.Set.Card

/-!
# The multiplicity of a projection on a finite union of sheets

The pushed area on the plane has density equal to the
number of points of the restricted fiber. There is no
finiteness assumption on the full fibers of the projection.
-/

namespace ZilberPink.Energy.PlaneAtlas

open MeasureTheory Set

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] (A : PlaneAtlas Ω)

def fiber (B : Set Ω) (z : ℂ) : Set Ω := B ∩ A.proj ⁻¹' {z}

def multiplicity (B : Set Ω) (z : ℂ) : ENNReal := (A.fiber B z).ncard

variable {A} {B : Set Ω}

theorem fiber_eq_empty {z : ℂ} (hz : z ∉ A.proj '' B) : A.fiber B z = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx => hz ⟨x,hx.1,hx.2⟩

theorem multiplicity_of_injective (hi : InjOn A.proj B) :
    A.multiplicity B = (A.proj '' B).indicator 1 := by
  classical
  funext z
  by_cases hz : z ∈ A.proj '' B
  · rw [indicator_of_mem hz]
    obtain ⟨x,hx,rfl⟩ := hz
    have he : A.fiber B (A.proj x) = {x} :=
      Subset.antisymm (fun _ hy => hi hy.1 hx hy.2) (singleton_subset_iff.mpr ⟨hx,rfl⟩)
    simp [multiplicity,he]
  · simp [multiplicity,fiber_eq_empty hz,indicator_of_notMem hz]

theorem FinitelyCovered.bounded (h : A.FinitelyCovered B) :
    ∃ d : ℕ, ∀ z, (A.fiber B z).Finite ∧ (A.fiber B z).ncard ≤ d := by
  classical
  obtain ⟨s,hs⟩ := h
  refine ⟨s.card,fun z => ?_⟩
  have he : A.fiber B z ⊆ (fun i => (A.chart i).lift z) '' (s : Set Ω) := by
    rintro x ⟨hx,hz⟩
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨i,hi,(congrArg (A.chart i).lift hz.symm).trans ((A.chart i).recover hm)⟩
  have ht := s.finite_toSet.image (fun i => (A.chart i).lift z)
  exact ⟨ht.subset he,(ncard_le_ncard he ht).trans ((ncard_image_le s.finite_toSet).trans_eq (ncard_coe_finset s))⟩

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω}

theorem EuclideanArea.map_density (h : A.EuclideanArea μ) (hc : A.FinitelyCovered B) (hm : MeasurableSet B) :
    Measurable (A.multiplicity B) ∧ (μ.restrict B).map A.proj = volume.withDensity (A.multiplicity B) := by
  have hh : B ⊆ B → Measurable (A.multiplicity B) ∧
      (μ.restrict B).map A.proj = volume.withDensity (A.multiplicity B) := by
    refine hc.induction hm (P := fun S => S ⊆ B → Measurable (A.multiplicity S) ∧
      (μ.restrict S).map A.proj = volume.withDensity (A.multiplicity S)) ?_ ?_ ?_
    · intro _
      have he : A.multiplicity ∅ = 0 := funext fun z => by simp [multiplicity,fiber]
      rw [he]
      exact ⟨measurable_const,by simp⟩
    · intro i S _ hS hi _
      have hs := image_measurable hS hi
      rw [multiplicity_of_injective ((A.chart i).injective.mono hi),withDensity_indicator_one hs]
      exact ⟨measurable_const.indicator hs,h.map_restrict hS hi⟩
    · intro S T _ hT hd ihS ihT hsub
      have hsb := subset_union_left.trans hsub
      have htb := subset_union_right.trans hsub
      obtain ⟨hs,hs'⟩ := ihS hsb
      obtain ⟨ht,ht'⟩ := ihT htb
      obtain ⟨d,hD⟩ := hc.bounded
      have he : A.multiplicity (S ∪ T) = A.multiplicity S + A.multiplicity T := by
        funext z
        have hf := (hD z).1
        have hd' : Disjoint (A.fiber S z) (A.fiber T z) := hd.mono inter_subset_left inter_subset_left
        have hu : A.fiber (S ∪ T) z = A.fiber S z ∪ A.fiber T z := union_inter_distrib_right _ _ _
        rw [Pi.add_apply,multiplicity,hu,ncard_union_eq hd' (hf.subset (inter_subset_inter_left _ hsb))
          (hf.subset (inter_subset_inter_left _ htb)),Nat.cast_add]
        rfl
      rw [he,Measure.restrict_union hd hT,Measure.map_add _ _ A.cont.measurable,hs',ht',withDensity_add_left hs]
      exact ⟨hs.add ht,rfl⟩
  exact hh Subset.rfl

theorem EuclideanArea.map_injective (h : A.EuclideanArea μ) (hc : A.FinitelyCovered B)
    (hm : MeasurableSet B) (hi : InjOn A.proj B) (ht : MeasurableSet (A.proj '' B)) :
    (μ.restrict B).map A.proj = volume.restrict (A.proj '' B) := by
  rw [(h.map_density hc hm).2,multiplicity_of_injective hi,withDensity_indicator_one ht]

theorem EuclideanArea.map_le (h : A.EuclideanArea μ) (hc : A.FinitelyCovered B) (hm : MeasurableSet B)
    {U : Set ℂ} (hU : MeasurableSet U) (hp : MapsTo A.proj B U)
    {d : ℕ} (hd : ∀ z, (A.fiber B z).ncard ≤ d) :
    (μ.restrict B).map A.proj ≤ (d : ENNReal) • volume.restrict U := by
  classical
  rw [(h.map_density hc hm).2,← withDensity_const,← withDensity_indicator hU]
  apply withDensity_mono
  refine .of_forall fun z => ?_
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz]
    exact Nat.cast_le.mpr (hd z)
  · have hf : z ∉ A.proj '' B := fun h' => hz (hp.image_subset h')
    simp [indicator_of_notMem hz,multiplicity,fiber_eq_empty hf]

end
end ZilberPink.Energy.PlaneAtlas
