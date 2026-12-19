import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous sections trivialize a local homeomorphism
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z}

def SectionOver (f : X → Y) (U : Set Y) :=
  {s : C(U,X) // ∀ y, f (s y) = y.val}

variable {U : Set Y}

theorem SectionOver.open_range (s : SectionOver f U) (ho : IsOpen U) (hf : IsLocalHomeomorph f) :
    IsOpen (range s.val) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨V,hV,hv,hi⟩ := hf.isLocallyInjective (s.val y)
  have h := ho.isOpenMap_subtype_val.image_mem_nhds ((s.val.continuous.tendsto y).eventually (hV.mem_nhds hv))
  rw [← s.2 y] at h
  filter_upwards [hf.continuous.continuousAt.eventually h,hV.mem_nhds hv] with x hx hx'
  obtain ⟨z,hz,he⟩ := hx
  exact ⟨z,hi hz hx' ((s.2 z).trans he)⟩

theorem even_of_sections (hf : IsLocalHomeomorph f) (ho : IsOpen U) {y : Y} (hy : y ∈ U)
    (hs : ∀ a : U, ∀ x, f x = a.val → ∃! s : SectionOver f U, s.val a = x) :
    IsEvenlyCovered f y (f ⁻¹' {y}) := by
  let I := SectionOver f U
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  let t := fun x : f ⁻¹' U => (⟨f x,x.2⟩ : U)
  have hu (x : f ⁻¹' U) := hs (t x) x.val rfl
  choose l hl hl' using hu
  let E : f ⁻¹' U ≃ U × I := {
    toFun := fun x => (t x,l x)
    invFun := fun p => ⟨p.2.val p.1,by rw [mem_preimage,p.2.2]; exact p.1.2⟩
    left_inv := fun x => Subtype.ext (hl x)
    right_inv := by
      rintro ⟨z,a⟩
      have hz : t ⟨a.val z,by rw [mem_preimage,a.2]; exact z.2⟩ = z := Subtype.ext (a.2 z)
      exact Prod.ext hz (hl' _ a (congrArg a.val hz)).symm }
  have hc : Continuous l := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    refine continuousAt_const.congr_of_eventuallyEq (f := fun _ => l x) ?_
    have hd := ((l x).open_range ho hf).eventually_mem (show x.val ∈ range (l x).val from ⟨t x,hl x⟩)
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hd] with z hz
    obtain ⟨a,ha⟩ := hz
    have ht : t z = a := Subtype.ext ((congrArg f ha.symm).trans ((l x).2 a))
    exact (hl' z (l x) ((congrArg (l x).val ht).trans ha)).symm
  have hf' : Continuous E := ((hf.continuous.comp continuous_subtype_val).subtype_mk _).prodMk hc
  have hg : Continuous E.symm := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h : Continuous (fun a : U × I => p.2.val a.1) := p.2.val.continuous.comp continuous_fst
    refine h.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto p).eventually ((isOpen_discrete {p.2}).eventually_mem rfl)] with a ha
    exact congrArg (fun s : I => s.val a.1) ha
  exact (show IsEvenlyCovered f y I from
    ⟨inferInstance,U,hy,ho,ho.preimage hf.continuous,⟨E,hf',hg⟩,fun _ => rfl⟩).to_isEvenlyCovered_preimage

end
end ZilberPink.Energy.Characters
