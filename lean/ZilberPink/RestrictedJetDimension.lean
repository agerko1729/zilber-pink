import ZilberPink.FlagOrbitDerivative

/-!
# Counting infinitesimal parameters of a constrained discrepancy

The base, the stabilizer in the larger Lie algebra and the
flag directions of the smaller Lie algebra suffice.
-/

namespace ZilberPink.Coordinates.Jets

open Module
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {d : ℕ}

theorem constrained_dimension (U V P Q : Submodule ℂ E) (W : Submodule ℂ (Vec d × U × V))
    (hw : ∀ (x : U) (y : V), (0,x,y) ∈ W → (y : E) ∈ Q → y = 0 ∧ (x : E) ∈ P) :
    (finrank ℂ W : ℤ) + Filtered.rank P U ≤ d + finrank ℂ U + Filtered.rank Q V := by
  let A := (U ⊓ P).subtype.leftInverse.comp U.subtype
  let B := (Q.mkQ.comp V.subtype).codRestrict (V.map Q.mkQ) fun y => ⟨y.val,y.property,rfl⟩
  let L := ((LinearMap.id : Vec d →ₗ[ℂ] Vec d).prodMap (A.prodMap B)).comp W.subtype
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    rintro ⟨⟨s,x,y⟩,ht⟩ h
    change (s,A x,B y) = (0,0,0) at h
    obtain ⟨hs,hxy⟩ := Prod.mk.inj h
    obtain ⟨ha,hb⟩ := Prod.mk.inj hxy
    subst s
    have hq : (y : E) ∈ Q := by
      rw [← Submodule.ker_mkQ Q]
      exact congrArg Subtype.val hb
    obtain ⟨hy,hp⟩ := hw x y ht hq
    have he : A x = (⟨x.val,x.property,hp⟩ : ↥(U ⊓ P)) :=
      LinearMap.leftInverse_apply_of_inj (U ⊓ P).ker_subtype ⟨x.val,x.property,hp⟩
    have hx' : x.val = 0 := congrArg Subtype.val (he.symm.trans ha)
    have hx : x = 0 := Subtype.ext hx'
    exact Subtype.ext (Prod.ext rfl (Prod.ext hx hy))
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  have hr := Filtered.map_add_kernel Q.mkQ V
  rw [Submodule.ker_mkQ] at hr
  rw [finrank_prod,finrank_prod,show finrank ℂ (Vec d) = d by simp] at hb
  unfold Filtered.rank
  omega

end
end ZilberPink.Coordinates.Jets
