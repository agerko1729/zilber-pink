import ZilberPink.ABZImage

/-!
# Invariance of the exceptional set

Although local analytic charts help to prove properness,
the exceptional set only uses the two Zariski topologies
and the underlying map.
-/

namespace ZilberPink

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]

def subvarietyAction (s : X ≃ₜ X) : Subvariety X ≃o Subvariety X where
  toFun := Cover.q s s.continuous s.isClosedMap
  invFun := Cover.q s.symm s.symm.continuous s.symm.isClosedMap
  left_inv W := by
    apply SetLike.coe_injective
    change s.symm '' s '' (W : Set X) = _
    simp only [image_image,Homeomorph.symm_apply_apply,image_id']
  right_inv W := by
    apply SetLike.coe_injective
    change s '' s.symm '' (W : Set X) = _
    simp only [image_image,Homeomorph.apply_symm_apply,image_id']
  map_rel_iff' := by
    intro Y Z
    change s '' (Y : Set X) ⊆ s '' (Z : Set X) ↔ (Y : Set X) ⊆ (Z : Set X)
    refine ⟨fun h x hx => ?_,image_mono⟩
    obtain ⟨y,hy,e⟩ := h ⟨x,hx,rfl⟩
    rwa [s.injective e] at hy

theorem sdim_subvarietyAction (s : X ≃ₜ X) (Y : Subvariety X) :
    sdim (subvarietyAction s Y) = sdim Y := by rw [sdim,Order.height_orderIso]; rfl

namespace Coordinates.ProjectiveModel.RegularInCharts

variable {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f) (s : X ≃ₜ X) (t : T ≃ₜ T) (h : ∀ x, t (f x) = f (s x))

include h

theorem imageClosure_action (Y : Subvariety X) :
    hf.imageClosure (subvarietyAction s Y) = subvarietyAction t (hf.imageClosure Y) := by
  apply SetLike.coe_injective
  change closure (f '' s '' (Y : Set X)) = t '' closure (f '' (Y : Set X))
  rw [t.image_closure,← image_comp,← image_comp,show t ∘ f = f ∘ s from funext h]

theorem liftsDimensions_of_action (Y Z : Subvariety X)
    (hh : hf.LiftsDimensions (subvarietyAction s Y) (subvarietyAction s Z)) :
    hf.LiftsDimensions Y Z := by
  intro U hZ hY
  have ht := hf.imageClosure_action s t h
  have h₁ : hf.imageClosure (subvarietyAction s Z) ≤ subvarietyAction t U := by
    rw [ht]
    exact (subvarietyAction t).monotone hZ
  have h₂ : subvarietyAction t U ≤ hf.imageClosure (subvarietyAction s Y) := by
    rw [ht]
    exact (subvarietyAction t).monotone hY
  obtain ⟨W,h₃,h₄,h₅,hd⟩ := hh _ h₁ h₂
  obtain ⟨A,rfl⟩ := (subvarietyAction s).surjective W
  rw [ht] at h₅ hd
  simp only [sdim_subvarietyAction] at hd
  exact ⟨A,(subvarietyAction s).le_iff_le.mp h₃,(subvarietyAction s).le_iff_le.mp h₄,
    (subvarietyAction t).le_iff_le.mp h₅,hd⟩

theorem maps_exceptional (Y : Subvariety X) :
    s '' hf.exceptional Y ⊆ hf.exceptional (subvarietyAction s Y) := by
  unfold exceptional
  rw [s.image_closure]
  apply closure_mono
  rintro _ ⟨x,hx,rfl⟩
  simp only [mem_iUnion] at *
  obtain ⟨Z,hZY,hn,hx⟩ := hx
  exact ⟨subvarietyAction s Z,(subvarietyAction s).monotone hZY,
    fun he => hn (hf.liftsDimensions_of_action s t h Y Z he),x,hx,rfl⟩

theorem exceptional_action (Y : Subvariety X) :
    s '' hf.exceptional Y = hf.exceptional (subvarietyAction s Y) := by
  have he : ∀ x, t.symm (f x) = f (s.symm x) := by
    intro x
    apply t.injective
    rw [t.apply_symm_apply,h,s.apply_symm_apply]
  have hb := hf.maps_exceptional s.symm t.symm he (subvarietyAction s Y)
  rw [show subvarietyAction s.symm (subvarietyAction s Y) = Y from (subvarietyAction s).symm_apply_apply _] at hb
  exact Subset.antisymm (hf.maps_exceptional s t h Y) fun x hx =>
    ⟨s.symm x,hb ⟨x,hx,rfl⟩,s.apply_symm_apply x⟩

end Coordinates.ProjectiveModel.RegularInCharts
end ZilberPink
