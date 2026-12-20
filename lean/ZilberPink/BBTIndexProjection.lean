import ZilberPink.RiemannModelExistence
import ZilberPink.RootCovering

/-!
# A finite branched projection to the affine line
-/

namespace ZilberPink.RiemannCover
open PathCover Filter Set Function Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω]

structure LineProjection (Ω : Type) [TopologicalSpace Ω] where
  j : Ω → ℂ
  P : Finset ℂ
  proper : IsProperMap j
  opens : IsOpenMap j
  finite : ∀ t, (j ⁻¹' {t}).Finite
  ordinary : ∀ u, j u ∉ P → ∃ U ∈ 𝓝 u, InjOn j U

namespace LineProjection
variable (B : LineProjection Ω)

def good : Set Ω := B.j ⁻¹' punctured B.P

def π : B.good → punctured B.P := (punctured B.P).restrictPreimage B.j

theorem open_good : IsOpen B.good := (isOpen_punctured _).preimage B.proper.continuous

theorem dense_good : Dense B.good := by
  apply Dense.preimage _ B.opens
  exact B.P.finite_toSet.countable.dense_compl ℂ

theorem over {t : ℂ} {p : Ω → Prop} (h : ∀ x, B.j x = t → ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ u in 𝓝 t, ∀ x, B.j x = u → p x := by
  let C := (interior {x | p x})ᶜ
  have hn : t ∉ B.j '' C := by rintro ⟨x,hx,he⟩; exact hx (mem_interior_iff_mem_nhds.mpr (h x he))
  filter_upwards [(B.proper.isClosedMap C isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds hn] with u hu x hx
  exact interior_subset (show x ∈ interior {x | p x} from by_contra fun he => hu ⟨x,he,hx⟩)

variable [T2Space Ω]

theorem covering : IsCoveringMap B.π := by
  have h : IsLocalHomeomorphOn B.j B.good := by
    apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
    intro x hx
    obtain ⟨U,hU,hi⟩ := B.ordinary x hx
    refine ⟨interior U,interior_mem_nhds.mpr hU,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ?_⟩
    exact ⟨B.proper.continuous.comp continuous_subtype_val,injOn_iff_injective.mp (hi.mono interior_subset),
      B.opens.restrict isOpen_interior⟩
  have h' : IsCoveringMapOn B.j (punctured B.P) :=
    B.proper.isClosedMap.isCoveringMapOn_of_openPartialHomeomorph (fun t _ => B.finite t)
      (fun x hx => by obtain ⟨e,he,he'⟩ := h x hx; exact ⟨e,he,he'.symm⟩)
  exact h'.isCoveringMap_restrictPreimage

def sheets : Sheets B.π := Classical.choice (by
  obtain ⟨t,ht⟩ := B.P.finite_toSet.exists_notMem
  apply exists_sheets B.covering ⟨t,ht⟩
  refine ((B.finite t).preimage Subtype.val_injective.injOn).subset ?_
  exact fun x hx => congrArg Subtype.val hx)

end LineProjection
end
end ZilberPink.RiemannCover
