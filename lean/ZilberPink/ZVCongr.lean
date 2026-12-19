import ZilberPink.ZVMap

/-!
# Relabeling a covering and its group

When the planar coordinates agree, the sets of
energies are identical for the transported representation.
-/

namespace ZilberPink.Energy.Cut

open Set Function Hermitian
open scoped Matrix.Norms.Elementwise

variable {F G Ω Θ : Type*} [Group F] [Group G] [TopologicalSpace Ω] [TopologicalSpace Θ]
  {r : ℕ} {X : FlatCover F Ω} {Y : FlatCover G Θ} {ρ : F →* Mat r} {τ : G →* Mat r}

private theorem values_sub_of_congr (h : X.base = Y.base) (f : Ω → Θ) (hf : Continuous f)
    (hz : ∀ p, Y.z (f p) = X.z p) (a : F → G)
    (ha : ∀ g p, f (X.deck g p) = Y.deck (a g) (f p)) (hr : ∀ g, τ (a g) = ρ g) :
    wholeValues Y τ ⊆ wholeValues X ρ := by
  rintro e ⟨M,hi,he⟩
  let N : FlatMetric X ρ :=
    { value := M.value ∘ f
      pos := fun p => M.pos (f p)
      localForm := M.localForm ∘ f
      smooth := fun p => by rw [← hz]; exact M.smooth (f p)
      agrees := fun p => (hf.continuousAt.eventually (M.agrees (f p))).mono fun q hq => by
        change M.value (f q) = M.localForm (f p) (X.z q)
        rw [← hz]; exact hq
      equivariant := fun g p => by simp only [comp_apply,ha,M.equivariant,hr] }
  have eq : N.baseDensity = M.baseDensity := by
    funext z
    by_cases hq : z ∈ X.base
    · obtain ⟨p,hp⟩ := X.onto ⟨z,hq⟩
      have hp' : X.z p = z := congrArg Subtype.val hp
      have ht := M.baseDensity_eq (f p)
      rw [hz] at ht
      rw [← hp',N.baseDensity_eq,ht]
      rfl
    · have hx : ¬ ∃ p, X.z p = z := fun ⟨p, hp⟩ => hq (hp ▸ (X.proj p).property)
      have hy : ¬ ∃ p, Y.z p = z := fun ⟨p, hp⟩ => hq (h.symm ▸ (hp ▸ (Y.proj p).property))
      simp only [FlatMetric.baseDensity,dif_neg hx,dif_neg hy]
  refine ⟨N,?_,?_⟩
  · rwa [eq,h]
  · rwa [FlatMetric.total,eq,h]

theorem wholeValues_congr (h : X.base = Y.base) (f : Ω ≃ₜ Θ) (a : F ≃* G)
    (hz : ∀ p, Y.z (f p) = X.z p)
    (ha : ∀ g p, f (X.deck g p) = Y.deck (a g) (f p)) (hr : ∀ g, τ (a g) = ρ g) :
    wholeValues X ρ = wholeValues Y τ := by
  refine Subset.antisymm (values_sub_of_congr h.symm f.symm f.symm.continuous ?_ a.symm ?_ ?_)
    (values_sub_of_congr h f f.continuous hz a ha hr)
  · intro p
    rw [← hz,f.apply_symm_apply]
  · intro g p
    apply f.injective
    rw [f.apply_symm_apply,ha,f.apply_symm_apply,a.apply_symm_apply]
  · intro g
    rw [← hr,a.apply_symm_apply]

end ZilberPink.Energy.Cut
