import ZilberPink.RealizedFamilyHorizontal

/-!
# Constructing a polarized integral variation from a positive differential system
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace RealizedFamily

open PathCover AffineLine Infinitesimal BoundaryFamily Matrix
variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {L : Mat r} {x : punctured P}
    {Γ : Subgroup (RationalChange r)} {Q : Matrix (Fin r) (Fin r) ℚ}
    {a : Fin r → ℤ} {w : ℤ} {B : ℂ → Mat r}

namespace PositiveSystem

variable (H : PositiveSystem A B x L Γ w a Q) {i j k y : Space P}

/-- The transition functions preserve a lattice in the marking at x.
The continuous data on each flat chart are the filtration steps.
Pure Hodge summands are taken from the pointwise polarization test. -/
def variation : Variation (model P) r where
  weight := w
  label := a
  patch := H.patch
  covers := H.covers
  openPatch i _ h := H.openPatch i h
  change := H.change
  id_change _ _ h := H.self h
  cocycle _ _ _ _ hi hj hk := H.cocycle hi hj hk
  locallyConstant _ _ _ hi hj := H.locallyConstant hi hj
  Q _ := Q
  H := H.hodge
  polarized _ _ hi := (H.hodge_spec hi).1
  isometry _ _ _ hi hj := H.isometric hi hj
  compatibility _ _ _ hi hj := H.compatible hi hj
  transversality _ _ _ hf hi := ⟨_,H.transverse hf hi⟩

def realization : Realization H.variation A where
  C := H.frame
  det i := H.det i (H.covers i)
  equation i := (H.localFrame i).solves _ (H.covers i)
  overlap i := (H.openPatch i (H.covers i)).mono fun y hy _ => by
    change H.frame y (coord y) * (H.change y i y).map (Int.castRingHom ℂ) = _
    rw [H.cast_change (H.covers y) hy,comparison,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (H.det y (H.covers y)))]

theorem adapted : FlatForm.Adapted H.realization B := by
  intro y p
  have hs (M N : Mat r) : step a (M*N) p = M.mulVec '' step a N p := columnSpace_mul ..
  change (H.frame y (coord y)).mulVec '' step a (H.hodge y y) p = step a (B (coord y)) p
  rw [← (H.hodge_spec (H.covers y)).2,← hs,initials,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (H.det y (H.covers y)))]

theorem marked : H.realization.C (of x.val x.property) x.val = L :=
  (H.localFrame (of x.val x.property)).initial rfl

include H in
/-- No family, arithmeticity or Hodge-locus hypothesis enters
this construction. Positivity on the punctured line and integral
monodromy are required in PositiveSystem. -/
theorem exists_variation :
    ∃ (V : Variation (model P) r) (R : Realization V A), V.weight = w ∧ V.label = a ∧
      (∀ i, V.Q i = Q) ∧ R.C (of x.val x.property) x.val = L ∧ FlatForm.Adapted R B :=
  ⟨H.variation,H.realization,rfl,rfl,fun _ => rfl,H.marked,H.adapted⟩

end PositiveSystem

end RealizedFamily
end
end ZilberPink.Fuchsian
