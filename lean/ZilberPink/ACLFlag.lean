import ZilberPink.ABPRanks
import ZilberPink.PolarizationSum

/-!
# Domain dimension at a point of the rational flag quotient

A rational change of marking taking one filtration to
another intertwines their pure Hodge decompositions.
It need not preserve the given polarizations.
-/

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

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z x y : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)

theorem pointOrbitRank_eq_of_chosen (h : V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y) :
    V.pointOrbitRank x = V.pointOrbitRank y := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let δ := PathConnectedSpace.somePath (M.point y) (M.point z)
  rw [V.chosenPeriodMap_eq_class hΓ γ,V.chosenPeriodMap_eq_class hΓ δ,flagClass_eq_iff] at h
  obtain ⟨e,_,he⟩ := h
  let f := (V.transportChange δ).reverse.comp (e.comp (V.transportChange γ))
  have hs (p) : f.l.mulVec '' step V.label (V.H x x) p = step V.label (V.H y y) p := by
    unfold f
    rw [RationalChange.comp_image,RationalChange.comp_image,← V.step_transportedFrame γ,← he]
    exact (V.transportChange δ).reverse_image (V.step_transportedFrame δ p).symm
  have hp := f.piece_image_of_step (V.polarized x x (V.covers x)) (V.polarized y y (V.covers y)) hs
  have hg : f.act '' V.markedGroup x x = V.markedGroup y y := f.pointGroup_eq hp
  have hh := f.rank_of_group_image (V.markedGroup_rational (V.covers x)) (V.markedGroup_rational (V.covers y)) hg
    V.label (V.H x x)
  have hf (p) : step V.label (f.l * V.H x x) p = step V.label (V.H y y) p :=
    (columnSpace_mul _ _ _).trans (hs p)
  rw [parabolicSpace_eq_of_step_eq hf] at hh
  exact hh.symm

end Variation
end ZilberPink.Coordinates
