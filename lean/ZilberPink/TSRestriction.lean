import ZilberPink.TSTensor
import ZilberPink.MTQuotientGroup

/-!
# Restricting a rational representation to a subspace

A left inverse of the inclusion gives coordinates on the
subspace. It need not be equivariant. The stabilizer of the
image is rational by duality with the kernel stabilizer.
-/

namespace ZilberPink.Coordinates.MTQuotient

open Set

variable {s t : ℕ} (P : MTQuotient s t)

/-- Exchange inclusion and projection by duality. -/
def dual : MTQuotient s t where
  q := P.sectionMap.transpose
  sectionMap := P.q.transpose
  right_inv := by rw [← Matrix.transpose_mul, P.right_inv, Matrix.transpose_one]
  rational_q σ := congrArg Matrix.transpose (P.rational_section σ)
  rational_section σ := congrArg Matrix.transpose (P.rational_q σ)

/-- Preservation of the image of the section. -/
def Preserves (A : Mat s) : Prop := A * P.sectionMap = P.sectionMap * P.l A

theorem preserves_of_intertwines {A : Mat s} {B : Mat t} (h : A * P.sectionMap = P.sectionMap * B) :
    P.Preserves A ∧ P.l A = B := by
  have he : P.l A = B := by
    rw [l_apply, Matrix.mul_assoc, h, ← Matrix.mul_assoc, P.right_inv, Matrix.one_mul]
  exact ⟨by rw [Preserves, he, h], he⟩

theorem l_mul_of_preserves (A : Mat s) {B : Mat s} (h : P.Preserves B) :
    P.l (A * B) = P.l A * P.l B := by
  rw [l_apply, Matrix.mul_assoc, Matrix.mul_assoc, h, l_apply P A]
  simp only [Matrix.mul_assoc]

theorem dual_l (A : Mat s) : P.dual.l A.transpose = (P.l A).transpose := by
  simp only [l_apply, dual, Matrix.transpose_mul, Matrix.mul_assoc]

theorem preserves_iff_respects (A : Mat s) : P.Preserves A ↔ P.dual.Respects A.transpose := by
  rw [Respects, dual_l]
  change P.Preserves A ↔ P.sectionMap.transpose * A.transpose = (P.l A).transpose * P.sectionMap.transpose
  simp only [← Matrix.transpose_mul, Matrix.transpose_inj, Preserves]

theorem preserves_iff_respects_dual {A : Mat s} (hA : A.det ≠ 0) :
    P.Preserves A ↔ P.dual.Respects A⁻¹.transpose := by
  rw [preserves_iff_respects, Matrix.transpose_nonsing_inv]
  have hd : A.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hu := isUnit_iff_ne_zero.mpr hd
  refine ⟨fun h => h.inv hd, fun h => ?_⟩
  have hh := h.inv (isUnit_iff_ne_zero.mp (A.transpose.isUnit_nonsing_inv_det hu))
  rwa [Matrix.nonsing_inv_nonsing_inv _ hu] at hh

theorem rational_preserves : RationalGroup {A : Mat s | A.det ≠ 0 ∧ P.Preserves A} := by
  let G := {A : Mat s | A.det ≠ 0}
  have hg : RationalGroup G := rational_GL
  have h := (RegularHom.inverseTranspose hg).rational_preimage hg P.dual.rational_respects
  have he : {A : Mat s | A.det ≠ 0 ∧ P.Preserves A} =
      {A | A ∈ G ∧ A⁻¹.transpose.det ≠ 0 ∧ P.dual.Respects A⁻¹.transpose} := by
    ext A
    constructor
    · rintro ⟨hd, hp⟩
      exact ⟨hd, (RegularHom.inverseTranspose hg).det_ne hg hd, (P.preserves_iff_respects_dual hd).mp hp⟩
    · rintro ⟨hd, _, hp⟩
      exact ⟨hd, (P.preserves_iff_respects_dual hd).mpr hp⟩
  rw [he]
  exact h

variable {r : ℕ} {G : Set (Mat r)} {F : Mat r → Mat s}

theorem regular_l_comp (h : RegularHom G F) (i j : Fin t) : FrameRegular (fun A => P.l (F A) i j) := by
  change FrameRegular (fun A => ∑ k, (∑ l, P.q i l * F A l k) * P.sectionMap k j)
  exact FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
    (FrameRegular.const _).mul (h.regular l k)).mul (FrameRegular.const _)

theorem regularHom_restriction (h : RegularHom G F) (hp : ∀ A ∈ G, P.Preserves (F A)) :
    RegularHom G (fun A => P.l (F A)) where
  regular := P.regular_l_comp h
  one := by rw [h.one, P.l_one]
  mul A hA B hB := by rw [h.mul A hA B hB, P.l_mul_of_preserves _ (hp B hB)]
  map σ A hA := by rw [h.map σ A hA, P.l_map]

theorem regularHom_quotient (h : RegularHom G F) (hp : ∀ A ∈ G, P.Respects (F A)) :
    RegularHom G (fun A => P.l (F A)) where
  regular := P.regular_l_comp h
  one := by rw [h.one, P.l_one]
  mul A hA B hB := by rw [h.mul A hA B hB, P.l_mul (hp A hA)]
  map σ A hA := by rw [h.map σ A hA, P.l_map]

end ZilberPink.Coordinates.MTQuotient
