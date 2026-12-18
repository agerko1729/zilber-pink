import ZilberPink.GenericDomain
import ZilberPink.HodgeDomainRegular
import ZilberPink.PolarizationSum
import ZilberPink.RealConnectedGroup

/-!
# The connected component in polarized flags

Quotienting frames by equality of filtrations gives the space
of polarized flags. If a rational similitude group contains
the Hodge torus at the reference flag, its real identity orbit
is exactly the connected component of that flag among those
whose Hodge torus is contained in the group.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {G : Set (Mat r)} {B : Mat r}

namespace PolarizedQuotient

/-- With trivial group the only identification is equality of flags. -/
theorem mk_bot_eq_iff (A C : polarizedFrames w a Q) :
    mk ⊥ A = mk ⊥ C ↔ ∀ p, step a A.val p = step a C.val p := by
  rw [mk_eq_iff]
  constructor
  · rintro ⟨e, he, hf⟩ p
    rw [Subgroup.mem_bot.mp he] at hf
    exact ((hf p).trans (one_step_image _ _ _)).symm
  · intro h
    exact ⟨1, Subgroup.one_mem _, fun p => (h p).symm.trans (one_step_image _ _ _).symm⟩

end PolarizedQuotient

namespace RationalGroup

open PolarizedQuotient
variable (hG : RationalGroup G) (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)
    (hQ : G ⊆ similitudeGroup Q)

include hG in
/-- Membership is the actual Mumford–Tate containment test
at any polarized splitting of the flag. -/
theorem mem_containmentFlags_iff {C : Mat r} (hC : Polarized w a Q C) :
    PolarizedQuotient.mk ⊥ ⟨C, hC.mem_polarizedFrames⟩ ∈ PolarizedQuotient.mk ⊥ '' containmentLocus w a Q G ↔ pointGroup w a C ⊆ G := by
  constructor
  · rintro ⟨A, ⟨H, hH, hh, ht⟩, he⟩
    have hf (p) : step a C p = step a H p := ((mk_bot_eq_iff _ _).mp he.symm p).trans (hh p)
    rw [pointGroup_eq_of_pieces_eq w a a C H (hC.piece_eq_of_step_eq hH hf)]
    exact pointGroup_le _ _ _ hG ht
  · intro h
    exact ⟨⟨C, hC.mem_polarizedFrames⟩, ⟨C, hC, fun _ => rfl, (torus_le_pointGroup _ _ _).trans h⟩, rfl⟩

include hG hB hQ in
/-- The orbit map from the identity component reaches every
class of the real domain, even after further identification. -/
theorem isPathConnected_domainFlags (Γ : Subgroup (RationalChange r)) :
    IsPathConnected (PolarizedQuotient.mk Γ '' genericDomain w a Q G B) := by
  letI := isPathConnected_iff_pathConnectedSpace.mp hG.isPathConnected_realIdentityGroup
  let F := fun T : realIdentityGroup G =>
    (⟨T.val * B, (hB.of_real_similitude_group hQ T.property).mem_polarizedFrames⟩ : polarizedFrames w a Q)
  have hF : Continuous F := (continuous_subtype_val.mul continuous_const).subtype_mk _
  have hm : Continuous (PolarizedQuotient.mk (w := w) (a := a) (Q := Q) Γ) := isQuotientMap_quotient_mk'.continuous
  have hr : range (PolarizedQuotient.mk Γ ∘ F) = PolarizedQuotient.mk Γ '' genericDomain w a Q G B := by
    ext x
    constructor
    · rintro ⟨T, rfl⟩
      exact ⟨F T, ⟨(F T).property.1, T.val, T.property, fun _ => rfl⟩, rfl⟩
    · rintro ⟨A, ⟨_, T, hT, he⟩, rfl⟩
      refine ⟨⟨T, hT⟩, (mk_eq_iff Γ _ _).mpr ⟨1, Γ.one_mem, fun p => ?_⟩⟩
      exact (he p).trans (one_step_image _ _ _).symm
  rw [← hr]
  exact isPathConnected_range (hm.comp hF)

include hG hB hT in
theorem isClopen_domainFlags :
    IsClopen (Subtype.val ⁻¹' (PolarizedQuotient.mk ⊥ '' genericDomain w a Q G B) :
      Set (DomainQuotient ⊥ (containmentLocus w a Q G))) := by
  let S := containmentLocus w a Q G
  let D := genericDomain w a Q G B
  have hs : DomainQuotient.LocallySaturated ⊥ S := by
    intro A _
    refine Eventually.of_forall fun C hC => ?_
    obtain ⟨T, ⟨H, hH, he, ht⟩, hc⟩ := hC
    exact ⟨H, hH, fun p => ((mk_bot_eq_iff _ _).mp hc.symm p).trans (he p), ht⟩
  have hq (t : RationalChange r) (ht : t ∈ (⊥ : Subgroup (RationalChange r))) (v u : Vec r) :
      pairing Q (t.l.mulVec v) (t.l.mulVec u) = pairing Q v u := by
    rw [Subgroup.mem_bot.mp ht, RationalChange.one_l, Matrix.one_mulVec, Matrix.one_mulVec]
  have h := (DomainQuotient.isOpenQuotientMap hq hs).isQuotientMap
  have he : DomainQuotient.project (Γ := ⊥) (D := S) ⁻¹' (Subtype.val ⁻¹' (PolarizedQuotient.mk ⊥ '' D)) =
      Subtype.val ⁻¹' D := by
    ext C
    constructor
    · rintro ⟨A, hA, hc⟩
      exact mem_orbitFrames_of_step_eq C.val.property.1 ((mk_bot_eq_iff _ _).mp hc.symm) hA
    · exact fun hC => ⟨C.val, hC, rfl⟩
  have hc := hG.isClopen_genericDomain hB hT
  exact ⟨h.isClosed_preimage.mp (he.symm ▸ hc.1), h.isOpen_preimage.mp (he.symm ▸ hc.2)⟩

include hG hB hT hQ in
/-- Connected component inside the containment locus of polarized flags. -/
theorem connectedComponentIn_containmentFlags :
    connectedComponentIn (PolarizedQuotient.mk ⊥ '' containmentLocus w a Q G)
      (PolarizedQuotient.mk ⊥ ⟨B, hB.mem_polarizedFrames⟩) =
      PolarizedQuotient.mk ⊥ '' genericDomain w a Q G B :=
  connectedComponentIn_eq_of_pathConnected_clopen
    ⟨⟨B, hB.mem_polarizedFrames⟩, hG.mem_real_orbit_self hB.basis, rfl⟩
    (image_mono (hG.genericDomain_subset_containmentLocus hB hT))
    (hG.isPathConnected_domainFlags hB hQ ⊥) (hG.isClopen_domainFlags hB hT)

end RationalGroup

namespace Variation

open PolarizedQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

include hs in
theorem pathConnectedSpace_hodgeDomain (Γ : Subgroup (RationalChange r)) :
    PathConnectedSpace (DomainQuotient Γ (V.hodgeDomain z)) :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((V.rational_genericGroup hs z).isPathConnected_domainFlags (V.polarized z z (V.covers z))
      (V.genericGroup_le_similitudeGroup hs z) Γ)

include hs in
theorem connectedComponentIn_hodgeDomain :
    connectedComponentIn (PolarizedQuotient.mk ⊥ '' containmentLocus V.weight V.label (V.Q z) (V.genericGroup z))
      (PolarizedQuotient.mk ⊥ ⟨V.H z z, (V.polarized z z (V.covers z)).mem_polarizedFrames⟩) =
      PolarizedQuotient.mk ⊥ '' V.hodgeDomain z :=
  (V.rational_genericGroup hs z).connectedComponentIn_containmentFlags
    (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z) (V.genericGroup_le_similitudeGroup hs z)

end Variation
end ZilberPink.Coordinates
