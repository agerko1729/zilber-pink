import ZilberPink.ConstantRank
import ZilberPink.ImageDirection

/-!
# Sections for a prescribed projection of an analytic image

At a submersive point of the projected map, use the rank bound
to reparametrize the constant-rank slice by projected image
coordinates. The resulting graph recovers the entire map germ.
-/

namespace ZilberPink.Coordinates.AnalyticImageMap

open Filter Function Module Set
open scoped Topology

variable {n k : ℕ} (F : AnalyticImageMap n k) (π : Vec n →L[ℂ] Vec k)
  {t : Vec F.d}

theorem exists_sheet (ht : t ∈ F.U) (hs : Surjective (fderiv ℂ (π ∘ F.f) t)) :
    ∃ g : Vec k → Vec n, AnalyticAt ℂ g (π (F.f t)) ∧ g (π (F.f t)) = F.f t ∧
      (∀ᶠ u in 𝓝 (π (F.f t)), g u ∈ F.f '' F.U ∧ π (g u) = u) ∧
      ∀ᶠ s in 𝓝 t, g (π (F.f s)) = F.f s := by
  have hf := F.analytic t ht
  let B := (fderiv ℂ F.f t).toLinearMap.range
  have hd : finrank ℂ B = finrank ℂ (Vec k) := by
    apply le_antisymm (by simpa using F.rank_le t ht)
    apply LinearMap.finrank_le_finrank_of_surjective (f := π.toLinearMap.domRestrict B)
    rw [fderiv_comp t π.differentiableAt hf.differentiableAt, π.fderiv] at hs
    intro y
    obtain ⟨v, hv⟩ := hs y
    exact ⟨⟨_, v, rfl⟩, hv⟩
  have hB : finrank ℂ B = k := by simpa using hd
  have hr : ∀ᶠ s in 𝓝 t, finrank ℂ (fderiv ℂ F.f s).toLinearMap.range ≤ finrank ℂ B :=
    (F.isOpen.eventually_mem ht).mono fun s hs => (F.rank_le s hs).trans_eq hB.symm
  obtain ⟨P, ℓ, hℓ, he, _, hh⟩ := ConstantRank.exists_slice hf hr
  let a := P (F.f t)
  let H := π ∘ F.f ∘ ℓ
  have hH : AnalyticAt ℂ H a := (π.analyticAt _).comp (hf.comp_of_eq hℓ he)
  have hHa : H a = π (F.f t) := congrArg (π ∘ F.f) he
  have heq : π ∘ F.f =ᶠ[𝓝 t] H ∘ (P ∘ F.f) := hh.mono fun _ h => congrArg π h
  have hp := (P.analyticAt _).comp hf
  have ho : Surjective (fderiv ℂ H a).toLinearMap := by
    rw [heq.fderiv_eq, fderiv_comp t hH.differentiableAt hp.differentiableAt] at hs
    exact fun y => let ⟨v, hv⟩ := hs y; ⟨fderiv ℂ (P ∘ F.f) t v, hv⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr ho
  let e := (LinearEquiv.ofBijective (fderiv ℂ H a).toLinearMap ⟨hi, ho⟩).toContinuousLinearEquiv
  have hD : HasStrictFDerivAt H e.toContinuousLinearMap a := hH.hasStrictFDerivAt
  let L := hD.localInverse H e a
  have hL : AnalyticAt ℂ L (H a) :=
    (hD.toOpenPartialHomeomorph H).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source
      hH hD.hasFDerivAt.fderiv
  have hl : L (H a) = a := hD.localInverse_apply_image
  let g := F.f ∘ ℓ ∘ L
  have h₀ : (ℓ ∘ L) (H a) = t := (congrArg ℓ hl).trans he
  have hg := hℓ.comp_of_eq hL hl
  rw [← hHa]
  refine ⟨g, hf.comp_of_eq hg h₀, congrArg F.f h₀, ?_, ?_⟩
  · filter_upwards [hg.continuousAt (F.isOpen.mem_nhds (h₀.symm ▸ ht)), hD.eventually_right_inverse]
      with u hu hv
    exact ⟨⟨_, hu, rfl⟩, hv⟩
  filter_upwards [hh, hp.continuousAt.eventually hD.eventually_left_inverse] with s hs hl
  change L (H (P (F.f s))) = P (F.f s) at hl
  change F.f (ℓ (L (π (F.f s)))) = F.f s
  rw [show π (F.f s) = H (P (F.f s)) from congrArg π hs, hl]
  exact hs.symm

end ZilberPink.Coordinates.AnalyticImageMap
