import ZilberPink.ACUProjected
import ZilberPink.RationalEmbedding

/-!
# Immersions for rational presentations of a domain

A simultaneous change of lattice and polarization conjugates
the stabilizers and retains the rank of the flag differential.
-/

namespace ZilberPink.Coordinates

open Set Filter DomainQuotient PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ}

namespace DomainQuotient.Identification

variable {w w' : ℤ} {a a' : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    {Γ Γ' : Subgroup (RationalChange r)} {e : RationalChange r}
    {D : Set (polarizedFrames w a Q)} {D' : Set (polarizedFrames w' a' Q')}
    {E : Identification Γ D Γ' D'}

theorem ActsBy.regularImageGerm (h : E.ActsBy e) {x : DomainQuotient Γ D}
    {F : Filter (DomainQuotient Γ D)} (hr : RegularImageGerm (E.homeo x) (map E.homeo F) k) :
    RegularImageGerm x F k := by
  obtain ⟨l,L,S,he,hs⟩ := hr
  rw [map_map] at he
  exact ⟨l,h.pullbackChart L,S,he,hs⟩

theorem ActsBy.stabilizerCount_eq (h : E.ActsBy e) (ha : a' = a) (hΓ : Γ' = e.conjugateGroup Γ)
    (x : DomainQuotient Γ D) : stabilizerCount (E.homeo x).val = stabilizerCount x.val := by
  subst a'
  subst Γ'
  obtain ⟨B,rfl⟩ := surjective_project x
  rw [E.homeo_project]
  let C := E.frame B
  have he (p) : step a C.val.val p = e.l.mulVec '' step a B.val.val p := by
    rw [show C.val.val = _ from h B]
    exact columnSpace_mul ..
  have he' (p) := e.reverse_image (he p).symm
  have hi (u v : RationalChange r) (S : Set (Vec r)) :
      (u * v).l.mulVec '' S = u.l.mulVec '' (v.l.mulVec '' S) := u.comp_image v S
  have ht (g : RationalChange r) :
      g ∈ flagStabilizer Γ B.val ↔ e * g * e⁻¹ ∈ flagStabilizer (e.conjugateGroup Γ) C.val := by
    constructor
    · intro hg
      refine ⟨(e.conj_mem_conjugateGroup Γ g).mpr hg.1,fun p => ?_⟩
      rw [he,← hi,inv_mul_cancel_right,hi,hg.2]
    intro hg
    refine ⟨(e.conj_mem_conjugateGroup Γ g).mp hg.1,fun p => ?_⟩
    have hh := congrArg (fun S : Set (Vec r) => e⁻¹.l.mulVec '' S) (hg.2 p)
    dsimp only at hh
    rw [← hi,show e⁻¹ * (e * g * e⁻¹) = g * e⁻¹ by simp [mul_assoc],hi] at hh
    change _ = step a B.val.val p
    change ∀ p, e⁻¹.l.mulVec '' step a C.val.val p = step a B.val.val p at he'
    rwa [he'] at hh
  exact (Nat.card_congr ((MulAut.conj e).toEquiv.subtypeEquiv ht)).symm

end DomainQuotient.Identification

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hΓ hl in
theorem regularImageGerm_of_flags {b : Vec k → DomainQuotient Γ (V.hodgeDomain z)} {B : Vec k → Mat r}
    (ha : AnalyticAt ℂ B 0) (hr : flagRank V.label B = k)
    (hm : ∀ᶠ t in 𝓝 0, ∃ C : V.hodgeDomain z, C.val.val = B t ∧ project C = b t)
    (hc : ∀ᶠ t in 𝓝 0, stabilizerCount (b 0).val ≤ stabilizerCount (b t).val) :
    RegularImageGerm (b 0) (map b (𝓝 0)) k := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let W := P.lattice.variation hs
  let e := P.lattice.e
  let E := P.identification
  let B' := fun t => e.l * B t
  let b' := E.homeo ∘ b
  have ha' : AnalyticAt ℂ B' 0 :=
    ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ e.l)).analyticAt _).comp ha
  have hm' : ∀ᶠ t in 𝓝 0, ∃ C : W.hodgeDomain z, C.val.val = B' t ∧ project C = b' t := by
    filter_upwards [hm] with t ht
    obtain ⟨C,hC,he⟩ := ht
    exact ⟨E.frame C,(P.acts C).trans (congrArg (e.l * ·) hC),
      (E.homeo_project C).symm.trans (congrArg E.homeo he)⟩
  obtain ⟨C,hC,_⟩ := hm.self_of_nhds
  obtain ⟨C',hC',_⟩ := hm'.self_of_nhds
  have hd : (B 0).det ≠ 0 := hC ▸ C.val.property.1
  have hd' : (B' 0).det ≠ 0 := hC' ▸ C'.val.property.1
  have he : flagKernel V.label B = flagKernel W.label B' :=
    e.flagKernel_eq (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j) hd
      (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha' i) j) hd'
      (.of_forall fun t p => (columnSpace_mul ..).symm)
  have hr' := (flagRank_eq_of_flagKernel_eq hd hd' he).symm.trans hr
  have hcount (t) : stabilizerCount (b' t).val = stabilizerCount (b t).val :=
    P.acts.stabilizerCount_eq rfl rfl _
  have hc' : ∀ᶠ t in 𝓝 0, stabilizerCount (b' 0).val ≤ stabilizerCount (b' t).val := by
    simpa only [hcount] using hc
  obtain ⟨l,⟨L⟩⟩ := W.exists_hodgeEmbeddingChart hs P.isometry P.integral P.normalizes (b' 0)
  apply P.acts.regularImageGerm
  rw [map_map]
  exact L.regularImageGerm_of_flags P.isometry P.integral
    (W.hodgeDomain_locallySaturated P.isometry P.normalizes hs) ha' hr' hm' hc'

end Variation
end ZilberPink.Coordinates
