import ZilberPink.BKUFieldPositiveFull
import ZilberPink.BKUFieldPositiveLine
import ZilberPink.PermutedSpinInduction
import ZilberPink.SpinArithSpecial

/-!
# Exact matching for moving variations on an algebraically punctured line

For a full system with arithmetic connection, existence of an
exactly matching projector at a transcendental parameter is
equivalent to maximal orbit rank. For rank three of weight zero
and positive period dimension, and for the moving systems with
rational ternary simple ideals, both conditions follow from the
arithmeticity results for ternary blocks.
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine Filter Set
open scoped Topology
noncomputable section

variable {F : Finset ℂ} {r d : ℕ} {x z : Space F} {V : Variation (model F) r}

theorem ArithmeticConnection.max_iff_allConjugatesMatch (h : ArithmeticConnection V)
    (hp : ∀ t ∈ F, IsAlgebraic ℚ t) (hv : V.FullMonodromyLie (smooth F) z)
    (hx : ¬ IsAlgebraic ℚ (coord x)) (L : (model F).ImmersedPlot (whole (Space F)) x d) :
    V.pointOrbitRank x = V.data.a (whole (Space F)) ↔
      ∃ D : V.ArithmeticPatch L, D.i = x ∧
        ∀ P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L,
          (D.projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (V.gradingVector x) := by
  refine ⟨fun hm => h.exists_patch_matching_of_max hp hv hm L, ?_⟩
  rintro ⟨D, _, he⟩
  obtain ⟨P⟩ := (stable_of_algebraic hp).exists_fieldProjection L
  have hr := D.rank_eq_of_linear (B:=ClosedFamily.plane F) P (he P).firstOrderMatch.not_failure
  rwa [envelope_of_transcendental _ hx] at hr

private theorem maximal (hp : ∀ t ∈ F, IsAlgebraic ℚ t) (hx : ¬ IsAlgebraic ℚ (coord x))
    (h : V.ArithmeticSpecials (B:=ClosedFamily.plane F)) :
    V.pointOrbitRank x = V.data.a (whole (Space F)) := by
  let hb := stable_of_algebraic hp
  have he := (Variation.arithmeticSpecials_iff_point_envelope (B:=ClosedFamily.plane F) hb).mp h x
  rwa [envelope_of_transcendental hb hx] at he

theorem exists_patch_matching_three (W : Variation (model F) 3)
    (hp : ∀ t ∈ F, IsAlgebraic ℚ t) (hw : W.weight = 0) (hm : 0 < W.data.p (whole (Space F)))
    (hx : ¬ IsAlgebraic ℚ (coord x)) (L : (model F).ImmersedPlot (whole (Space F)) x d) :
    ∃ D : W.ArithmeticPatch L, D.i = x ∧
      ∀ P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L,
        (D.projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (W.gradingVector x) := by
  have ha := (ScottMotion.arithmetic_iff_omissions hp (ScottMotion.defaultMark_algebraic F)).mpr
    (SpinSquare.omits_three W _)
  exact ha.exists_patch_matching_of_max hp (W.fullMonodromyLie_three (smooth F) hw hm x)
    (maximal hp hx (SpinSquare.PointField.specials_low_rank (V:=W) hp (by norm_num))) L

namespace SpinSquare.Permuted

variable (E : V.MonodromySplit (smooth F) z) (hp : ∀ t ∈ F, IsAlgebraic ℚ t) (hE : TernaryIdeals E)
    (hx : ¬ IsAlgebraic ℚ (coord x)) (L : (model F).ImmersedPlot (whole (Space F)) x d)

include hE hx in
theorem exists_patch_matching_moving :
    ∃ D : E.moving.variation.ArithmeticPatch L, D.i = x ∧
      ∀ P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L,
        (D.projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (E.moving.variation.gradingVector x) := by
  have h := (ArithmeticConnection.iff_moving E hp).mp (arithmetic_ternary E hE hp)
  exact h.exists_patch_matching_of_max hp E.fullLie (maximal hp hx (moving_specials E hp hE)) L

include hE hx in
theorem exists_patch_matching_full (hw : V.weight = 0) (hv : V.FullMonodromyLie (smooth F) z) :
    ∃ D : V.ArithmeticPatch L, D.i = x ∧
      ∀ P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L,
        (D.projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (V.gradingVector x) :=
  (arithmetic_ternary E hE hp).exists_patch_matching_of_max hp hv (maximal hp hx (full_specials E hp hE hw hv)) L

end SpinSquare.Permuted
end
end ZilberPink.Fuchsian
