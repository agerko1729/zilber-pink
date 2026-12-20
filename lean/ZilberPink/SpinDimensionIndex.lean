import ZilberPink.QuadraticSliceMonodromy

/-! A finite-index condition at one mark suffices to preserve full monodromy Lie algebra. -/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B A : ModelObj} {r : ℕ} (V : Variation B.M r) {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (x : A.X)

theorem pullback_genericGroup_le : (V.pullback hf).genericGroup x ⊆ V.genericGroup (f x) := by
  rintro T ⟨y,γ,U,hU,rfl⟩
  exact ⟨f y,hf.onPath γ,U,hU,congrArg (fun g : RationalChange r => g.act U)
    (V.pullback_transportChange hf γ).symm⟩

variable {V} {z : B.X}

theorem FullMonodromyLie.pullback_of_finite_index (h : V.FullMonodromyLie B.smooth z)
    (hi : ((V.pullback hf).monodromyGroup x).relIndex (V.monodromyGroup (f x)) ≠ 0) :
    (V.pullback hf).FullMonodromyLie A.smooth x := by
  let W := V.pullback hf
  have he : lieSpace (W.rational_algebraicMonodromy x) = lieSpace (V.rational_algebraicMonodromy (f x)) :=
    SetLike.coe_injective (lie_matrixClosure_eq (V.pullback_monodromyGroup_le hf x) hi)
  refine le_antisymm (W.lie_algebraicMonodromy_le A.smooth x) ?_
  rw [he,h.at_point (f x)]
  exact lieSpace_mono _ _ (V.pullback_genericGroup_le hf x)

theorem FullMonodromyLie.domain_of_finite_index (h : V.FullMonodromyLie B.smooth z)
    (hi : ((V.pullback hf).monodromyGroup x).relIndex (V.monodromyGroup (f x)) ≠ 0) :
    (V.pullback hf).data.a (whole A.X) = V.data.a (whole B.X) := by
  have hw := h.pullback_of_finite_index hf x hi
  have he : lieSpace ((V.pullback hf).rational_algebraicMonodromy x) = lieSpace (V.rational_algebraicMonodromy (f x)) :=
    SetLike.coe_injective (lie_matrixClosure_eq (V.pullback_monodromyGroup_le hf x) hi)
  have hd : (V.pullback hf).data.g (whole A.X) = V.data.g (whole B.X) := by
    rw [hw.group_dimension x,h.group_dimension (f x),monodromyDimension,monodromyDimension,he]
  obtain ⟨y,_,hy⟩ := ((V.pullback hf).group_isGreatest (whole A.X)).1
  have hh : V.dimPointLie (f y) = V.data.g (whole B.X) := hy.trans hd
  exact V.domain_pullback_of_max hf (V.orbit_of_max_group_smooth B.smooth (Y:=whole B.X) (mem_univ _) hh)

end
end ZilberPink.Coordinates.Variation
