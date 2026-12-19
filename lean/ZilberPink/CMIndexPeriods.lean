import ZilberPink.CMIndexGalois

/-!
# Transferring a primitive period equation along an automorphism of j
-/

namespace ZilberPink.Legendre

open CM Delta
noncomputable section

theorem Delta.primitivePoints_map {m : ℕ} {z w : ℂ} (hz : z ∈ primitivePoints m)
    (hw : 0 < w.im) {σ : ℂ ≃+* ℂ} (he : σ (J z) = J w) : w ∈ primitivePoints m := by
  have hz' := primitivePoints_subset _ hz
  obtain ⟨x,h₀,h₁,hx⟩ := exists_jInvariant (J z+768)
  have ht := (exceptional_iff_singular_modulus h₀ h₁).mpr ⟨z,points_upper hz',points_quadratic hz',hx⟩
  have ht' := exceptional_stable ht σ
  have hu : jInvariant (σ x) = J w + 768 := by rw [← map_jInvariant,hx,map_add,map_ofNat,he]
  obtain ⟨v,hv,hq,hh⟩ := (exceptional_iff_singular_modulus ht'.1 ht'.2.1).mp ht'
  have hw' := quadratic_of_J_eq hw hv hq (add_right_cancel (hu.symm.trans hh))
  obtain ⟨n,_,hn⟩ := exists_primitivePoints hw hw'
  rw [(conjugate_primitive_iff hz hn).mp ⟨σ,he⟩]
  exact hn

theorem Delta.primitivePoints_map_iff {m : ℕ} {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    {σ : ℂ ≃+* ℂ} (he : σ (J z) = J w) : z ∈ primitivePoints m ↔ w ∈ primitivePoints m :=
  ⟨fun h => primitivePoints_map h hw he,fun h => primitivePoints_map (σ := σ.symm) h hz (by rw [← he,σ.symm_apply_apply])⟩

theorem primitivePoints_of_jInvariant {x z : ℂ} (hx : x ∈ exceptional) (hz : 0 < z.im)
    (he : J z+768 = jInvariant x) : z ∈ primitivePoints (discIndex x) :=
  primitivePoints_map (σ := RingEquiv.refl _) (mem_discIndex hx).2 hz
    (add_right_cancel ((J_patch _ (Patch.covers hx.1 hx.2.1)).trans he.symm))

end
end ZilberPink.Legendre
