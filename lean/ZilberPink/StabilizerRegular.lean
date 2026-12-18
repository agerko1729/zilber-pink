import ZilberPink.DomainLocalMove
import ZilberPink.HodgeDomainRegular

/-!
# Regularity along a stabilizer stratum

An invertible matrix preserving domain frames in both directions
and commuting with a common flag stabilizer preserves the regular
germ test on the quotient. This applies to a transport in the
real identity component of the generic group.
-/

namespace ZilberPink.Coordinates

open Set DomainQuotient PolarizedQuotient
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {T : Mat r} {B C : D}

namespace DomainQuotient

private theorem exists_left_move (ht : MapsTo (T * ·) (frames D) (frames D)) :
    ∃ f : D → D, Continuous f ∧ ∀ B, (f B).val.val = T * B.val.val := by
  have hm (B : D) : ∃ C : D, C.val.val = T * B.val.val := by
    obtain ⟨C, hC, he⟩ := ht ⟨B.val, B.property, rfl⟩
    exact ⟨⟨C, hC⟩, he⟩
  choose f hf using hm
  refine ⟨f, ?_, hf⟩
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun B => (f B).val.val)
  simp only [hf]
  exact continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)

theorem regular_univ_iff_of_transport
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (hd : LocallySaturated Γ D)
    (he : flagStabilizer Γ B.val = flagStabilizer Γ C.val) (hT : T.det ≠ 0)
    (ht : MapsTo (T * ·) (frames D) (frames D)) (hu : MapsTo (T⁻¹ * ·) (frames D) (frames D))
    (hcomm : ∀ e ∈ flagStabilizer Γ B.val, Commute T e.l)
    (hstep : ∀ p, step a C.val.val p = step a (T * B.val.val) p) (k : ℕ) :
    Regular univ (project (Γ := Γ) B) k ↔ Regular univ (project (Γ := Γ) C) k := by
  have hunit := isUnit_iff_ne_zero.mpr hT
  obtain ⟨f, cf, hf⟩ := exists_left_move ht
  obtain ⟨g, cg, hg⟩ := exists_left_move hu
  have hgf (A : D) : g (f A) = A := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hg, hf, T.nonsing_inv_mul_cancel_left _ hunit]
  have hfg (A : D) : f (g A) = A := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hf, hg, T.mul_nonsing_inv_cancel_left _ hunit]
  let E : D ≃ₜ D := ⟨⟨f, g, hgf, hfg⟩, cf, cg⟩
  have hs (p) : step a C.val.val p = step a (E B).val.val p :=
    (hstep p).trans (congrArg (step a · p) (hf B).symm)
  have hproj : project (Γ := Γ) (E B) = project C :=
    Subtype.ext ((mk_eq_iff Γ _ _).mpr ⟨1, Γ.one_mem, fun p => (hs p).trans (one_step_image _ _ _).symm⟩)
  have hrev (e : RationalChange r) (he' : e ∈ flagStabilizer Γ (E B).val) : Commute T⁻¹ e.l := by
    have hm : e ∈ flagStabilizer Γ B.val := by
      rw [he]
      exact ⟨he'.1, fun p => by rw [hs, he'.2]⟩
    have h : T⁻¹ * (T * e.l) * T⁻¹ = T⁻¹ * (e.l * T) * T⁻¹ :=
      congrArg (fun A : Mat r => T⁻¹ * A * T⁻¹) (hcomm e hm).eq
    rw [T.nonsing_inv_mul_cancel_left _ hunit, mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ hunit] at h
    exact h.symm
  rw [← hproj]
  exact regular_univ_iff_of_move hQ hI hd E B hf hg hcomm hrev k

end DomainQuotient

namespace RationalGroup

variable {G : Set (Mat r)} {A : Mat r} (hG : RationalGroup G) (hA : Polarized w a Q A)
    (hS : G ⊆ similitudeGroup Q)

include hG hA hS in
theorem mapsTo_domainFrames (ht : T ∈ realIdentityGroup G) :
    MapsTo (T * ·) (frames (genericDomain w a Q G A)) (frames (genericDomain w a Q G A)) := by
  rw [frames_genericDomain hA hS]
  intro C hC
  have hd : (T * C).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hG.det_ne (realIdentityGroup_subset ht)) hC.1
  exact hG.mem_real_orbit_trans ⟨hd, T, ht, fun _ => rfl⟩ hC

end RationalGroup

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {B C : V.hodgeDomain z}

theorem regular_univ_iff_of_transport (hs : M.Smooth)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hd : LocallySaturated Γ (V.hodgeDomain z))
    (he : flagStabilizer Γ B.val = flagStabilizer Γ C.val) (ht : T ∈ realIdentityGroup (V.genericGroup z))
    (hcomm : ∀ e ∈ flagStabilizer Γ B.val, Commute T e.l)
    (hstep : ∀ p, step V.label C.val.val p = step V.label (T * B.val.val) p) (k : ℕ) :
    Regular univ (project (Γ := Γ) B) k ↔ Regular univ (project (Γ := Γ) C) k := by
  have hG := V.rational_genericGroup hs z
  have hA := V.polarized z z (V.covers z)
  have hS := V.genericGroup_le_similitudeGroup hs z
  exact DomainQuotient.regular_univ_iff_of_transport hQ hI hd he (hG.det_ne (realIdentityGroup_subset ht))
    (hG.mapsTo_domainFrames hA hS ht) (hG.mapsTo_domainFrames hA hS (hG.inv_mem_realIdentityGroup ht))
    hcomm hstep k

end Variation
end ZilberPink.Coordinates
