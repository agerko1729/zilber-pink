import ZilberPink.HodgeDomainRegular
import ZilberPink.RemarkingTransport

/-!
# Generic period domains under a change of lattice

All transported point groups transform by the same conjugation
in the reference marking. Left multiplication identifies the
domains in the space of frames even when the polarization has
also been changed.
-/

namespace ZilberPink.Coordinates

open Set DomainQuotient

variable {r : ℕ}

theorem RationalChange.image_real_orbit (e : RationalChange r) (a : Fin r → ℤ)
    (G : Set (Mat r)) (B : Mat r) :
    (e.l * ·) '' orbitFrames a (realIdentityGroup G) B =
      orbitFrames a (realIdentityGroup (e.act '' G)) (e.l * B) := by
  apply Subset.antisymm
  · rintro _ ⟨A, hA, rfl⟩
    exact e.mem_real_orbit_mul (mapsTo_image e.act G) hA
  · intro A hA
    have hi : MapsTo e.reverse.act (e.act '' G) G := by
      rintro _ ⟨T, ht, rfl⟩
      rwa [e.reverse_act]
    have hm := e.reverse.mem_real_orbit_mul hi hA
    change e.v * A ∈ orbitFrames a (realIdentityGroup G) (e.v * (e.l * B)) at hm
    rw [← mul_assoc, e.vl, one_mul] at hm
    exact ⟨e.v * A, hm, by simp only [← mul_assoc, e.lv, one_mul]⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {V : Variation M r} {x z : X}

theorem frames_hodgeDomain (V : Variation M r) (hs : M.Smooth) (z : X) :
    frames (V.hodgeDomain z) = orbitFrames V.label (realIdentityGroup (V.genericGroup z)) (V.H z z) :=
  frames_genericDomain (V.polarized z z (V.covers z)) (V.genericGroup_le_similitudeGroup hs z)

namespace ReferenceLattice

variable (D : V.ReferenceLattice z) (hs : M.Smooth)

theorem transportedGroup_eq (γ : Path (M.point x) (M.point z)) :
    ((D.variation hs).transportChange γ).act '' (D.variation hs).markedGroup x x =
      D.e.act '' ((V.transportChange γ).act '' V.markedGroup x x) := by
  let W := D.variation hs
  have he (U : Variation M r) : (U.transportChange γ).act '' U.markedGroup x x =
      pointGroup U.weight U.label (U.transportedFrame γ).val :=
    (U.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  rw [he W, he V, D.transportedFrame hs γ]
  exact (D.e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)).symm

theorem genericGroup_eq : (D.variation hs).genericGroup z = D.e.act '' V.genericGroup z := by
  apply Subset.antisymm
  · rintro T ⟨x, γ, hT⟩
    rw [D.transportedGroup_eq hs γ] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    exact ⟨S, ⟨x, γ, hS⟩, rfl⟩
  · rintro _ ⟨S, ⟨x, γ, hS⟩, rfl⟩
    refine ⟨x, γ, ?_⟩
    rw [D.transportedGroup_eq hs γ]
    exact mem_image_of_mem _ hS

theorem frames_hodgeDomain_eq :
    frames ((D.variation hs).hodgeDomain z) = (D.e.l * ·) '' frames (V.hodgeDomain z) := by
  rw [(D.variation hs).frames_hodgeDomain hs z, V.frames_hodgeDomain hs z,
    D.genericGroup_eq hs, D.H_self hs, D.e.image_real_orbit]
  rfl

end ReferenceLattice
end Variation
end ZilberPink.Coordinates
