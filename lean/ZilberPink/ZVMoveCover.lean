import ZilberPink.ZVMotion

/-!
# Transporting a planar covering along a homeomorphism

The covering space and its deck transformations stay
fixed. Only the projection and its open base move.
-/

namespace ZilberPink.Energy.Cut

open Set Function Hermitian

noncomputable section

variable {F Ω : Type*} [TopologicalSpace Ω] (X : FlatCover F Ω) (e : ℂ ≃ₜ ℂ)

def moveCover : FlatCover F Ω where
  base := e '' X.base
  open_base := e.isOpenMap _ X.open_base
  proj := (e.image X.base) ∘ X.proj
  cover := X.cover.homeomorph_comp (e.image X.base)
  onto := (e.image X.base).surjective.comp X.onto
  deck := X.deck
  continuous := X.continuous
  preserves := fun a p => congrArg (e.image X.base) (X.preserves a p)
  transitive := fun p q he => X.transitive p q ((e.image X.base).injective he)

@[simp] theorem moveCover_z (p : Ω) : (moveCover X e).z p = e (X.z p) := rfl

theorem moveCover_punctures {I : Type*} {q q' : I → ℂ}
    (hx : X.base = (range q)ᶜ) (he : ∀ i, e (q i) = q' i) :
    (moveCover X e).base = (range q')ᶜ := by
  change e '' X.base = _
  rw [hx,Set.image_compl_eq e.bijective,← range_comp,show e ∘ q = q' from funext he]

def moveMarking (h : ContDiff ℝ 1 (e : ℂ → ℂ)) (h' : ContDiff ℝ 1 (e.symm : ℂ → ℂ)) :
    MarkedMotion X (moveCover X e) where
  forward :=
    { base := e
      bij := e.injective.injOn.bijOn_image
      smooth := fun _ _ => h.contDiffAt
      lift := id
      continuous := continuous_id
      proj := fun _ => rfl
      equivariant := fun _ _ => rfl }
  backward :=
    { base := e.symm
      bij := ⟨fun _ ⟨z,hz,he⟩ => by rw [← he,e.symm_apply_apply]; exact hz,e.symm.injective.injOn,
        fun z hz => ⟨e z,⟨z,hz,rfl⟩,e.symm_apply_apply z⟩⟩
      smooth := fun _ _ => h'.contDiffAt
      lift := id
      continuous := continuous_id
      proj := fun p => (e.symm_apply_apply (X.z p)).symm
      equivariant := fun _ _ => rfl }
  left_inv := fun z _ => e.symm_apply_apply z
  right_inv := fun z _ => e.apply_symm_apply z

end
end ZilberPink.Energy.Cut
