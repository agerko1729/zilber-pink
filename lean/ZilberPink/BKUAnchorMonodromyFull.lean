import ZilberPink.BKUAnchorMonodromy
import ZilberPink.BKUAnchorSpecials
import ZilberPink.ABATorus

/-!
# Descent when the monodromy Lie algebra contains the grading

It suffices that the Hodge grading belong to the algebraic monodromy
Lie algebra at a single point of the smooth piece. Full monodromy
Lie algebra on that piece is a sufficient condition.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {Y : Subvariety B.X} {y : (AnchorSpread.piece B Y).B.X}

local notation "P" => AnchorSpread.piece B Y
local notation "z" => SmoothPiece.val (AnchorSpread.piece B Y) y

theorem domain_envelope_of_monodromy_grade
    (hg : grade V.weight V.label (V.H z z) ∈ lie ((V.pullback (P).regular).algebraicMonodromy y)) :
    V.data.a (hb.envelope Y) = V.data.a Y := by
  let W := V.pullback (P).regular
  let H := W.rational_algebraicMonodromy y
  let F := parabolicSpace V.label (V.H z z)
  have h₁ : V.data.a (hb.envelope Y) ≤ Filtered.rank F (lieSpace H) := by
    refine (V.domain_envelope_le_normalizer hb y).trans ?_
    exact GradeProjection.rank_le_of_normalizes (V.polarized _ _ (V.covers z)).basis hg
      (GradingLie.closed_lie H) (fun _ hX => lie_normalizer_iff.mp hX.2)
  have h₂ : Filtered.rank F (lieSpace H) ≤ W.data.a (whole (P).B.X) := by
    rw [W.domain_eq_generic_rank y]
    exact Filtered.rank_mono _ (W.lie_algebraicMonodromy_le (P).B.smooth y)
  have he : (P).regular.imageClosure (whole (P).B.X) = Y := by
    apply SetLike.coe_injective
    change closure ((P).val '' univ) = _
    rw [image_univ, (P).closure_range]
  rw [(V.pullback_ranks (P).regular B.smooth _).2, he] at h₂
  exact le_antisymm (h₁.trans h₂) (V.domain_mono (hb.le_envelope Y))

theorem domain_envelope_of_fullMonodromyLie
    (h : (V.pullback (P).regular).FullMonodromyLie (P).B.smooth y) :
    V.data.a (hb.envelope Y) = V.data.a Y := by
  apply V.domain_envelope_of_monodromy_grade hb (y := y)
  let W := V.pullback (P).regular
  have ht := pointGroup_le _ _ _ (W.rational_algebraicMonodromy y) (h.torus_le_at y)
  exact lieSpace_mono (W.markedGroup_rational (W.covers y)) (W.rational_algebraicMonodromy y) ht
    (grade_mem_lie W.weight W.label _ (W.polarized y y (W.covers y)).basis)

include hb in
theorem pathSpecial_defined_of_fullMonodromyLie (hY : Y ∈ V.pathSpecial)
    (h : (V.pullback (P).regular).FullMonodromyLie (P).B.smooth y) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) :=
  (V.pathSpecial_defined_iff_envelope hb hY).mpr (V.domain_envelope_of_fullMonodromyLie hb h)

end
end ZilberPink.Coordinates.Variation
