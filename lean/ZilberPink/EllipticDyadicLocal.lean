import ZilberPink.GaloisFunctionRational
import ZilberPink.ChartCover

/-! Arithmetic morphisms of punctured planes are local homeomorphisms away from ramification. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Topology

variable {P Q : Finset ℂ} (F : PlaneFunction P Q) (hd : ∀ z ∉ P, deriv F.val z ≠ 0)

include hd in
theorem localHomeomorph : IsLocalHomeomorph F.map := by
  have ho : IsOpenMap F.map := by
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    have h := (F.analytic x.property).hasStrictDerivAt
    let N := hd x.val x.property
    have hv := (F.analytic x.property).analyticAt_localInverse N
    have hm := hv.continuousAt.tendsto
    rw [(h.eventually_left_inverse N).self_of_nhds] at hm
    have hi : Subtype.val '' U ∈ 𝓝 x.val :=
      ((isOpen_punctured _).isOpenMap_subtype_val U hU).mem_nhds ⟨x,hx,rfl⟩
    have hh := (hm.eventually hi).and (h.eventually_right_inverse N)
    filter_upwards [continuous_subtype_val.continuousAt.eventually hh] with y hy
    obtain ⟨z,hz,he⟩ := hy.1
    exact ⟨z,hz,Subtype.ext ((congrArg F.val he).trans hy.2)⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  have he := (F.analytic x.property).hasStrictDerivAt.eventually_left_inverse (hd _ x.property)
  obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp (continuous_subtype_val.continuousAt (x:=x) |>.eventually he)
  refine ⟨U,hu.mem_nhds hx,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨F.map.continuous.comp continuous_subtype_val,?_,ho.comp hu.isOpenMap_subtype_val⟩⟩
  intro y z h
  have hk : F.val y.val.val = F.val z.val.val := congrArg Subtype.val h
  have ha := hU y.property
  have hb := hU z.property
  exact Subtype.ext (Subtype.ext (ha.symm.trans ((congrArg _ hk).trans hb)))

end
end ZilberPink.EllipticDyadic
