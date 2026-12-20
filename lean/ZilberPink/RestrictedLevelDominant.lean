import ZilberPink.RestrictedLevelArithmetic
import ZilberPink.AANLoopChange
import ZilberPink.GOTransport

/-! A dominant change of base both kills the level action and puts all loops in the real identity component. -/

namespace ZilberPink.Coordinates.Variation

open Function Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)

include hs in
theorem exists_dominant_connectedLevel (l : ℕ) [NeZero l] :
    ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
      DenseRange f ∧ ∀ t, (V.pullback hf).monodromyGroup t ≤
        (V.pullback hf).connectedPrincipalGroup B.smooth t l := by
  let z := Classical.arbitrary X
  let H := (V.connectedPrincipalGroup hs z l).comap (V.loopChange z)
  haveI : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,show H = (V.connectedPrincipalGroup hs z l).comap (V.loopChange z) from rfl,Subgroup.index_comap,
      MonoidHom.range_eq_map,V.loopChange_top]
    exact Subgroup.relIndex_ne_zero_trans (V.connectedPrincipalGroup_index hs z l)
      (V.integralGenericGroup_relIndex_monodromy hs z)
  obtain ⟨B,f,hf,hd,hk⟩ := M.exists_dominant_kernel hs z H.normalCore Subgroup.FiniteIndex.index_ne_zero
  refine ⟨B,f,hf,hd,?_⟩
  rintro x e ⟨γ,rfl⟩
  letI := M.pathConnected_points
  let δ := PathConnectedSpace.somePath (M.point z) (M.point (f x))
  let β := (δ.trans (hf.onPath γ)).trans δ.symm
  have hm : V.transportChange β ∈ V.connectedPrincipalGroup hs z l := H.normalCore_le (hk x γ δ)
  obtain ⟨_,hR,hp⟩ := (V.mem_connectedPrincipalGroup hs z l _).mp hm
  let t := V.transportChange δ
  have he : t * V.transportChange β * t⁻¹ = (V.pullback hf).transportChange γ := by
    unfold β t
    rw [transportChange_trans_mul,transportChange_trans_mul,transportChange_symm]
    simp [mul_assoc,pullback_transportChange]
  apply ((V.pullback hf).mem_connectedPrincipalGroup B.smooth x l _).mpr
  refine ⟨(V.pullback hf).transportChange_integral γ,?_,he ▸ hp.conjugate (V.transportChange_integral δ)⟩
  rw [V.pullback_genericGroup hf hs B.smooth hd x,← he]
  exact t.maps_realIdentityGroup (V.transport_maps_genericGroup δ) hR

end
end ZilberPink.Coordinates.Variation
