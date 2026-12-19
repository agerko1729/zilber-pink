import ZilberPink.MarkingHomotopyLift
import ZilberPink.MarkingHomotopyPlane
import ZilberPink.ZVMoveCover

/-!
# Equality of transported planar energy sets

The two moved coverings admit equivariant lifts of the
identity in both directions. Thus every energy realized
in one is realized in the other. Only differentiability
and a small derivative displacement are needed.
-/

namespace ZilberPink.Energy.Cut

open Set Function unitInterval Hermitian MeasureTheory

variable {F Ω Θ : Type*} [TopologicalSpace Ω] [TopologicalSpace Θ]
  {X : FlatCover F Ω} {Y : FlatCover F Θ} {f g : ℂ ≃ₜ ℂ}

theorem marked_moveCover_id (X : FlatCover F Ω)
    (hg : Differentiable ℝ (g : ℂ → ℂ)) (hf : Differentiable ℝ (f : ℂ → ℂ))
    (hgd : ∀ z, ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (hfd : ∀ z, ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (he : EqOn g f X.baseᶜ) :
    ∃ φ : MarkedMap (moveCover X g) (moveCover X f), φ.base = id := by
  obtain ⟨H,hc,h₀,h₁,hm⟩ := exists_plane_homotopy hf hg hfd hgd he.symm
  let K : I × ℂ → ℂ := fun u => H (u.1,g.symm u.2)
  have hk : Continuous K := hc.comp (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd))
  have hb : (moveCover X g).base = (moveCover X f).base := plane_image_eq he
  refine markedMap_of_homotopy (X := moveCover X g) (Y := moveCover X f) (g := id)
    hk ?_ continuous_id (fun _ _ => rfl) ?_ ?_ ?_ (fun _ _ => contDiffAt_id)
  · rintro t _ ⟨z,hz,rfl⟩
    change H (t,g.symm (g z)) ∈ f '' X.base
    rw [g.symm_apply_apply]
    exact hm t hz
  · intro p
    change H (0,g.symm (g (X.z p))) = f (X.z p)
    rw [g.symm_apply_apply,h₀]
  · intro z _
    change H (1,g.symm z) = z
    rw [h₁,g.apply_symm_apply]
  · rw [hb]
    exact bijOn_id _

variable [Group F] {r : ℕ} {ρ : F →* Mat r}

theorem MarkedMap.wholeValues_subset_of_id (φ : MarkedMap X Y) (he : φ.base = id) :
    wholeValues Y ρ ⊆ wholeValues X ρ := by
  have hb : X.base = Y.base := by simpa only [he,image_id] using φ.bij.image_eq
  rintro e ⟨M,hi,rfl⟩
  have hc : EqOn M.baseDensity (φ.pull M).baseDensity X.base := by
    intro z hz
    obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
    have ht : X.z p = z := congrArg Subtype.val hp
    have hq : Y.z (φ.lift p) = X.z p := by rw [φ.proj,he,id_eq]
    have hM := M.baseDensity_eq (φ.lift p)
    rw [hq] at hM
    rw [← ht,hM,(φ.pull M).baseDensity_eq]
    change density (M.localForm (φ.lift p)) _ = density (M.localForm (φ.lift p) ∘ φ.base) _
    rw [he,comp_id]
  rw [← hb] at hi ⊢
  refine ⟨φ.pull M,hi.congr_fun hc X.open_base.measurableSet,?_⟩
  unfold FlatMetric.total
  rw [setIntegral_congr_fun X.open_base.measurableSet hc]

theorem wholeValues_moveCover_eq (X : FlatCover F Ω) (ρ : F →* Mat r)
    (hg : Differentiable ℝ (g : ℂ → ℂ)) (hf : Differentiable ℝ (f : ℂ → ℂ))
    (hgd : ∀ z, ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (hfd : ∀ z, ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (he : EqOn g f X.baseᶜ) :
    wholeValues (moveCover X g) ρ = wholeValues (moveCover X f) ρ := by
  obtain ⟨φ,hφ⟩ := marked_moveCover_id X hg hf hgd hfd he
  obtain ⟨ψ,hψ⟩ := marked_moveCover_id X hf hg hfd hgd he.symm
  exact Subset.antisymm (ψ.wholeValues_subset_of_id hψ) (φ.wholeValues_subset_of_id hφ)

theorem wholeEnergy_moveCover_eq (X : FlatCover F Ω) (ρ : F →* Mat r)
    (hg : Differentiable ℝ (g : ℂ → ℂ)) (hf : Differentiable ℝ (f : ℂ → ℂ))
    (hgd : ∀ z, ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (hfd : ∀ z, ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (he : EqOn g f X.baseᶜ) :
    wholeEnergy (moveCover X g) ρ = wholeEnergy (moveCover X f) ρ :=
  congrArg sInf (wholeValues_moveCover_eq X ρ hg hf hgd hfd he)

end ZilberPink.Energy.Cut
