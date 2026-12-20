import ZilberPink.RealizedFamilyAtlas

/-!
# The pointwise splitting and its integral compatibility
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

def hodge (i y : Space P) : Mat r := by
  classical
  exact if h : y ∈ H.patch i then (H.flags i h).2.choose else 0

theorem hodge_spec (hi : y ∈ H.patch i) : Polarized w a Q (H.hodge i y) ∧
    ∀ p, step a (H.initials i (coord y)) p = step a (H.hodge i y) p := by
  rw [hodge,dif_pos hi]
  exact (H.flags i hi).2.choose_spec

theorem isometric (hi : y ∈ H.patch i) (hj : y ∈ H.patch j) (v u : Vec r) :
    let M := (H.change i j y).map (Int.castRingHom ℂ)
    pairing Q (M.mulVec v) (M.mulVec u) = pairing Q v u := by
  obtain ⟨e,he,he'⟩ := H.comparison_mem i j hi hj
  rw [H.cast_change hi hj,he']
  exact H.isometry he v u

theorem compatible (hi : y ∈ H.patch i) (hj : y ∈ H.patch j) (p : ℤ) :
    ((H.change i j y).map (Int.castRingHom ℂ)).mulVec '' piece a (H.hodge j y) p = piece a (H.hodge i y) p := by
  obtain ⟨e,_,he⟩ := H.comparison_mem i j hi hj
  rw [H.cast_change hi hj,he]
  apply e.piece_image_of_step (H.hodge_spec hj).1 (H.hodge_spec hi).1 _ p
  intro q
  rw [← (H.hodge_spec hi).2,← (H.hodge_spec hj).2,← he]
  have hs (M T : Mat r) : step a (M*T) q = M.mulVec '' step a T q := columnSpace_mul ..
  rw [← hs,comparison,initials,initials,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (H.det j hj))]

end PositiveSystem

end RealizedFamily
end
end ZilberPink.Fuchsian
