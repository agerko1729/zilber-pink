import ZilberPink.PolarizationSum
import ZilberPink.NGComplex

/-! A rational change of marking preserving the flags preserves their pure pieces. -/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B C : Mat r} {Q P : Matrix (Fin r) (Fin r) ℚ}

theorem RationalChange.piece_image_of_step (e : RationalChange r) (hB : Polarized w a Q B)
    (hC : Polarized w a P C) (h : ∀ p, e.l.mulVec '' step a B p = step a C p) (p : ℤ) :
    e.l.mulVec '' piece a B p = piece a C p := by
  have hf {Q P : Matrix (Fin r) (Fin r) ℚ} {B C : Mat r} (e : RationalChange r) (hB : Polarized w a Q B)
      (hC : Polarized w a P C) (h : ∀ p, e.l.mulVec '' step a B p = step a C p) :
      MapsTo e.l.mulVec (piece a B p) (piece a C p) := by
    intro x hx
    rw [hB.piece_iff_steps] at hx
    rw [hC.piece_iff_steps,e.star_mulVec_l,← h,← h]
    exact ⟨mem_image_of_mem _ hx.1,mem_image_of_mem _ hx.2⟩
  refine Subset.antisymm (hf e hB hC h).image_subset ?_
  intro v hv
  exact ⟨e.v.mulVec v,hf e.reverse hC hB (fun i => e.reverse_image (h i)) hv,
    by rw [Matrix.mulVec_mulVec,e.lv,Matrix.one_mulVec]⟩

end ZilberPink.Coordinates
