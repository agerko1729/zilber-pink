import ZilberPink.PolarizedCopies
import ZilberPink.ACLFlag
import ZilberPink.ACBDomain
import ZilberPink.ACKGerm
import ZilberPink.ABPBoundary

/-!
# Balanced integral copies in a period quotient

Any integral isometry preserves the test. Near each polarized
flag a finite list of candidate tensors suffices. This gives
equations in flag parameters even at a class with stabilizer.
-/

namespace ZilberPink.Coordinates

open Set Filter Tensor DomainQuotient ComplexGerms
open scoped Topology Matrix.Norms.Elementwise

variable {r m k : ℕ}

namespace DomainQuotient

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (D : Set (polarizedFrames w a Q)) (Γ : Subgroup (RationalChange r))
    (R : Matrix (Fin r) (Fin r) ℚ) (v : Word r m k → ℂ)

def copyLocus : Set (DomainQuotient Γ D) :=
  {y | ∃ C : D, project C = y ∧ ∃ B, Polarized w a Q B ∧
    (∀ p, step a C.val.val p = step a B p) ∧ ∃ u ∈ copies R Q v, Balanced w a B u}

variable (hQ : ∀ e ∈ Γ, ∀ u t, pairing Q (e.l.mulVec u) (e.l.mulVec t) = pairing Q u t)
    (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
theorem project_mem_copyLocus (C : D) {H : Mat r} (hH : Polarized w a Q H)
    (he : ∀ p, step a C.val.val p = step a H p) :
    project C ∈ copyLocus D Γ R v ↔ ∃ u ∈ copies R Q v, Balanced w a H u := by
  refine ⟨?_,fun h => ⟨C,rfl,H,hH,he,h⟩⟩
  rintro ⟨A,hA,B,hB,hstep,hu⟩
  obtain ⟨e,hm,heq⟩ := (PolarizedQuotient.mk_eq_iff Γ A.val C.val).mp (congrArg Subtype.val hA)
  have hh (p) : e.l.mulVec '' step a B p = step a H p := by rw [← hstep,← heq,he]
  exact (balanced_copy_iff_of_isometry hB.basis hH.basis e (hI _ hm) (hQ _ hm)
    (e.piece_image_of_step hB hH hh)).mp hu

include hQ hI in
theorem zerosAt_copyLocus {d : ℕ} (hv : IntegralVec v) {C : D} (L : Parameter C d) :
    ZerosAt (L.toQuotient Γ ⁻¹' copyLocus D Γ R v) 0 := by
  let F := fun t => (L.lift t).val.val
  have ha (i j) : AnalyticAt ℂ (fun t => F t i j) 0 := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp L.analytic i) j
  obtain ⟨S,hS,he⟩ := exists_copy_equations ha (L.lift 0).val.property R hv
  apply hS.congr
  filter_upwards [he] with t ht
  obtain ⟨_,H,hH,he⟩ := (L.lift t).val.property
  exact (ht H hH he).trans (project_mem_copyLocus D Γ R v hQ hI (L.lift t) hH he).symm

end DomainQuotient

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (hQ : ∀ e ∈ Γ, ∀ u t, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec t) = pairing (V.Q z) u t)
    (hI : ∀ e ∈ Γ, e.integral) (i : X) (v : Word r m k → ℂ)

include hs hΓ hl hQ hI in
theorem analytic_copyLocus (hv : IntegralVec v) :
    AnalyticSubset (copyLocus (V.hodgeDomain z) Γ (V.Q i) v) := by
  let A := copyLocus (V.hodgeDomain z) Γ (V.Q i) v
  have he (C : V.hodgeDomain z) (d : ℕ) (L : Parameter C d) : ZerosAt (L.toQuotient Γ ⁻¹' A) 0 :=
    zerosAt_copyLocus _ _ _ _ hQ hI hv L
  refine ⟨isClosed_of_closure_subset fun x hx => ?_,fun C _ => he C⟩
  obtain ⟨C,rfl⟩ := surjective_project x
  obtain ⟨L⟩ := V.exists_hodgeParameter hs C
  have h₀ : 0 ∈ closure (L.toQuotient Γ ⁻¹' A) := by
    apply mem_closure_iff_nhds.mpr
    intro B hB
    obtain ⟨_,⟨t,ht,rfl⟩,ha⟩ := mem_closure_iff_nhds.mp hx _ (V.domainParameter_covers hs hΓ hl L hB)
    exact ⟨t,ht,ha⟩
  have hh := (he C _ L).near_closed.self_of_nhds h₀
  change project (L.lift 0) ∈ A at hh
  rwa [L.center] at hh

include hQ hI in
theorem preimage_copyLocus :
    (V.hodgePeriodMap hΓ hs ∘ M.point) ⁻¹' copyLocus (V.hodgeDomain z) Γ (V.Q i) v = V.orbitLocus i v := by
  letI := M.pathConnected_points
  ext x
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := (V.transportedFrame γ).val
  have hB := V.polarized_transportedFrame γ
  let C : V.hodgeDomain z := ⟨⟨B,hB.mem_polarizedFrames⟩,V.transportedFrame_mem_hodgeDomain hs γ⟩
  have he := V.project_hodgeDomain_eq_of_step hs hΓ γ C (fun _ => rfl)
  change V.hodgePeriodMap hΓ hs (M.point x) ∈ copyLocus (V.hodgeDomain z) Γ (V.Q i) v ↔ x ∈ V.orbitLocus i v
  rw [← he,project_mem_copyLocus _ _ _ _ hQ hI C hB (fun _ => rfl),V.mem_orbitLocus_iff (V.covers x)]
  exact (balanced_copy_iff_of_isometry (V.polarized _ _ (V.covers x)).basis hB.basis (V.transportChange γ)
    (V.transportChange_integral γ) (V.transportChange_isometry γ) (fun p => (columnSpace_mul ..).symm)).symm

end Variation
end ZilberPink.Coordinates
