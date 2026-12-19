import ZilberPink.EARestriction
import ZilberPink.FlagOrbitDerivative

/-!
# Bounding a kernel by the orbit increment

Infinitesimal changes in a lowering slice inject into the
ambient Lie space modulo the parabolic. Changes preserving
the flag on an endomorphism subsystem cost no more dimensions
than the difference of the two orbit ranks.
-/

namespace ZilberPink.Coordinates.EndHodge

open Module
open scoped Matrix.Norms.Elementwise

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {B : Mat r} {C : Mat s} {P : MTQuotient (r*r) s} {G : Set (Mat r)}

noncomputable def projectedAd (P : MTQuotient (r*r) s) : Mat r →ₗ[ℂ] Mat s :=
  P.l.comp (fderiv ℂ action 1).toLinearMap

theorem map_projectedAd (w : ℤ) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hc : P.Compatible 0 (label a) (action B) b C) :
    (lieSpace (rational_pointGroup w a B hB)).map (projectedAd P) =
      lieSpace (rational_pointGroup 0 b C hC) := by
  rw [projectedAd, Submodule.map_comp, map_lieSpace w a hB, hc.map_lieSpace (action_det_ne hB) hC]

theorem projectedAd_parabolic (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hc : P.Compatible 0 (label a) (action B) b C)
    (ha : WeightZeroMap P.sectionMap b C (label a) (action B)) :
    parabolicSpace a B ≤ (parabolicSpace b C).comap (projectedAd P) := by
  intro X hX p v hv
  change (P.q * fderiv ℂ action 1 X * P.sectionMap).mulVec v ∈ _
  rw [fderiv_action_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  apply WeightZeroMap.maps_step hc (action_det_ne hB) hC p
  apply (ad_mem_parabolic_iff hB X).mpr hX
  exact ha.maps_step hC (action_det_ne hB) p hv

private theorem finrank_disjoint_le (K U F : Submodule ℂ (Mat r)) (D : Submodule ℂ (Mat s))
    (L : Mat r →ₗ[ℂ] Mat s) (hu : K ≤ U) (hk : K ≤ D.comap L) (hf : F ≤ D.comap L)
    (hd : Disjoint K F) :
    (finrank ℂ K : ℤ) ≤ Filtered.rank F U - Filtered.rank D (U.map L) := by
  rw [Filtered.rank_map_of_iff L (D.comap L) D U (fun _ _ => Iff.rfl)]
  have he := Submodule.finrank_sup_add_finrank_inf_eq K (U ⊓ F)
  have hh : K ⊓ (U ⊓ F) = ⊥ := (hd.mono_right inf_le_right).eq_bot
  rw [hh, finrank_bot, add_zero] at he
  have hs : K ⊔ (U ⊓ F) ≤ U ⊓ D.comap L := sup_le (le_inf hu hk) (inf_le_inf_left _ hf)
  have h := Submodule.finrank_mono hs
  unfold Filtered.rank
  omega

theorem finrank_le_orbit_increment (hG : RationalGroup G) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hc : P.Compatible 0 (label a) (action B) b C)
    (ha : WeightZeroMap P.sectionMap b C (label a) (action B))
    (ht : hodgeTorus w a B ⊆ G) (K : Submodule ℂ (Mat r))
    (hl : ∀ X ∈ K, ∀ i j, a j ≤ a i → X i j = 0)
    (hg : ∀ X ∈ K, sandwich B B⁻¹ X ∈ lieSpace hG)
    (hp : ∀ X ∈ K, projectedAd P (sandwich B B⁻¹ X) ∈ parabolicSpace b C) :
    (finrank ℂ K : ℤ) ≤ Filtered.rank (parabolicSpace a B) (lieSpace hG) -
      Filtered.rank (parabolicSpace b C) (lieSpace (rational_pointGroup 0 b C hC)) := by
  let J := sandwich B B⁻¹
  have hu := isUnit_iff_ne_zero.mpr hB
  have hi (X : Mat r) : sandwich B⁻¹ B (J X) = X := by
    change B⁻¹ * (B * X * B⁻¹) * B = _
    simp only [mul_assoc, B.nonsing_inv_mul hu, mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  let U := K.map J
  have he : finrank ℂ K ≤ finrank ℂ U := by
    let f : K →ₗ[ℂ] U := (J.comp K.subtype).codRestrict U fun x => ⟨x.val, x.property, rfl⟩
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    intro x y h
    exact Subtype.ext ((hi x.val).symm.trans ((congrArg (fun u : U => sandwich B⁻¹ B u.val) h).trans (hi y.val)))
  have hd : Disjoint U (parabolicSpace a B) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨X, hX, rfl⟩ hf
    have hh : J X ∈ endFiltration a B 0 := by rw [endFiltration_zero]; exact hf
    rw [mem_endFiltration_iff hB, hi] at hh
    have hz : X = 0 := by
      ext i j
      exact (le_or_gt (a j) (a i)).elim (hl X hX i j) (fun h => hh i j (by omega))
    rw [hz, map_zero]
  have hh := finrank_disjoint_le U (lieSpace hG) (parabolicSpace a B) (parabolicSpace b C)
    (projectedAd P) (by rintro _ ⟨X, hX, rfl⟩; exact hg X hX) (by rintro _ ⟨X, hX, rfl⟩; exact hp X hX)
    (projectedAd_parabolic hB hC hc ha) hd
  have h := lieSpace_mono (rational_pointGroup w a B hB) hG (pointGroup_le w a B hG ht)
  have hk := Filtered.rank_mono (parabolicSpace b C) (Submodule.map_mono (f := projectedAd P) h)
  rw [map_projectedAd w hB hC hc] at hk
  omega

end ZilberPink.Coordinates.EndHodge
