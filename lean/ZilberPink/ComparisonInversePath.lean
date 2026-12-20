import ZilberPink.ComparisonTransportHeight

/-!
# Inverting a height comparison without inverting the group map

If the generic Lie dimensions agree, the differential of
the representation admits a linear inverse on its image.
It recovers all the point Lie spaces in the reference marking.
-/

namespace ZilberPink.Coordinates.Variation.LocalHodgeRepresentation

open Set Module Function IntegralImages Tensor
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {r s : ℕ}

private theorem inverse_on_lie_image {F : Mat r →ₗ[ℂ] Mat s} {U : Submodule ℂ (Mat r)} {T : Submodule ℂ (Mat s)}
    (he : U.map F = T) (hd : finrank ℂ U = finrank ℂ T) :
    ∃ L : Mat s →ₗ[ℂ] Mat r, ∀ B : Submodule ℂ (Mat r), B ≤ U → (B.map F).map L = B := by
  let A := F.domRestrict U
  have hm (v : U) : A v ∈ T := he ▸ ⟨v,v.property,rfl⟩
  let G := A.codRestrict T hm
  have hs : Surjective G := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy,he'⟩ := he.ge hx
    exact ⟨⟨y,hy⟩,Subtype.ext he'⟩
  have hi : Injective A := fun _ _ h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs (Subtype.ext h)
  obtain ⟨C,hC⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L := U.subtype.comp C
  have hL (v) (hv : v ∈ U) : L (F v) = v := congrArg Subtype.val (DFunLike.congr_fun hC (⟨v,hv⟩ : U))
  refine ⟨L,fun B hb => le_antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [hL x (hb hx)]
  exact fun x hx => ⟨F x,⟨x,hx,rfl⟩,hL x (hb hx)⟩

variable {S : ModelObj} {V : Variation S.M r} {W : Variation S.M s} (h : V.LocalHodgeRepresentation W)
    (hd : V.data.g (whole S.X) = W.data.g (whole S.X))
include h hd

theorem reverse_path_height :
    ∃ (z : S.X) (d : ℕ), ∀ (x : S.X) (γ : Path (S.M.point x) (S.M.point z)),
      pointBasisHeight V.weight V.label (V.transportedFrame γ).val ≤
        (2+pointBasisHeight W.weight W.label (W.transportedFrame γ).val)^d := by
  obtain ⟨z,hz,hv⟩ := (V.group_isGreatest (whole S.X)).1
  have hw := W.group_of_max_orbit_smooth S.smooth hz (h.max_of_max S.smooth hz (V.orbit_of_max_group_smooth S.smooth hz hv))
  obtain ⟨φ,hφ⟩ := h.preferred z
  have hr := hφ.self.2.2.1
  have hf := hr.map_lieSpace (V.polarized _ _ hφ.self.1).basis (W.polarized _ _ hφ.self.2.1).basis hφ.self.2.2.2
  obtain ⟨L,hL⟩ := inverse_on_lie_image hf (hv.trans (hd.trans hw.symm))
  let p := V.testFormat
  obtain ⟨d,hb⟩ := basisHeight_map L W.weight W.label p.1 p.2
  refine ⟨z,d,fun x γ => ?_⟩
  let B := V.transportedFrame γ
  let C := W.transportedFrame γ
  have he := pointGroup_le _ _ _ (V.rational_genericGroup S.smooth z) (V.torus_transportedFrame γ)
  rw [V.genericGroup_eq_of_max S.smooth hv] at he
  have ht (t : ℂ) (ht : t ≠ 0) := transported_operator_eq S.smooth hr ht (hφ.mono fun _ hk => hk.2.2.2 t ht) γ
  have hm := (hr.restrict he).map_lieSpace B.property C.property ht
  apply hb (W.polarized_transportedFrame γ) (V.polarized_transportedFrame γ)
  rw [← hm]
  exact hL _ (lieSpace_mono _ _ he)

end
end ZilberPink.Coordinates.Variation.LocalHodgeRepresentation
