import ZilberPink.BKUSymmetryRigid
import ZilberPink.ABLGeometric
import ZilberPink.MRSpan

/-!
# Filtered dimension on the range of a commuting projector

The grading projected to an invariant summand acts on that summand
by the same commutator as the original grading.
-/

namespace ZilberPink.Fuchsian.CurveSymmetry

open Coordinates AffineLine Matrix
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {E X Y : Mat r} {G : Set (Mat r)} {U : Submodule ℂ (Mat r)}

def supportRank (V : Variation (model P) r) (x : Space P) (E : Mat r) : ℤ :=
  Filtered.rank (parabolicSpace V.label (V.H x x))
    ((lieSpace (V.rational_genericGroup (smooth P) x)).map (sandwich E E))

theorem commute_lie (hc : ∀ T ∈ G, Commute E T) (hX : X ∈ lie G) : Commute E X := by
  have hg : G ⊆ ((GradeProjection.bracket E).ker : Set (Mat r)) :=
    fun T ht => sub_eq_zero.mpr (hc T ht).eq
  exact sub_eq_zero.mp (lie_subset_submodule hg hX)

theorem projected_bracket (hX : Commute E X) (hY : Commute E Y) :
    (E*X*E)*Y - Y*(E*X*E) = X*(E*Y*E) - (E*Y*E)*X := by
  have h₁ : (E*X*E)*Y = X*(E*Y*E) := by
    rw [hX.eq,mul_assoc,mul_assoc,hY.eq, mul_assoc,← mul_assoc E Y E,hY.eq,mul_assoc]
  have h₂ : (E*Y*E)*X = Y*(E*X*E) := by
    rw [hY.eq,mul_assoc,mul_assoc,hX.eq,mul_assoc,← mul_assoc E X E,hX.eq,mul_assoc]
  rw [h₁,h₂]

theorem parabolic_mul {a : Fin r → ℤ} {B : Mat r}
    (hX : X ∈ parabolicSpace a B) (hY : Y ∈ parabolicSpace a B) : X*Y ∈ parabolicSpace a B := by
  intro p v hv
  rw [← Matrix.mulVec_mulVec]
  exact hX p _ (hY p v hv)

variable (V : Variation (model P) r) (x : Space P) (E : Mat r)
    (hc : ∀ T ∈ V.genericGroup x, Commute E T)

include hc in
theorem projected_grade_parabolic :
    E * grade V.weight V.label (V.H x x) * E ∈ parabolicSpace V.label (V.H x x) := by
  let T := grade V.weight V.label (V.H x x)
  have hb := (V.polarized _ _ (V.covers x)).basis
  have he : E ∈ parabolicSpace V.label (V.H x x) :=
    EndHodge.parabolic_of_commute_grade hb E (commute_lie hc (grade_generic V x)).eq
  have ht : T ∈ parabolicSpace V.label (V.H x x) := EndHodge.parabolic_of_commute_grade hb T rfl
  exact parabolic_mul (parabolic_mul he ht) he

include hc in
theorem supportRank_le (hn : V.genericGroup x ⊆ normalizer U)
    (hu : E * grade V.weight V.label (V.H x x) * E ∈ U) :
    supportRank V x E ≤ Filtered.rank (parabolicSpace V.label (V.H x x)) U := by
  let H := V.rational_genericGroup (smooth P) x
  let B := V.H x x
  let T := grade V.weight V.label B
  let L := lowerCoordinates V.label B
  have hb : B.det ≠ 0 := (V.polarized _ _ (V.covers x)).basis
  have hg : T ∈ lieSpace H := grade_generic V x
  have hT : ∀ Y ∈ U, GradeProjection.bracket T Y ∈ U := fun _ h => commutator_mem_of_normalizes hn hg h
  have hmap : ((lieSpace H).map (sandwich E E)).map L ≤ U.map L := by
    rintro _ ⟨_,⟨X,hX,rfl⟩,rfl⟩
    have he : GradeProjection.bracket T (sandwich E E X) ∈ U := by
      change T * (E*X*E) - (E*X*E) * T ∈ U
      rw [← projected_bracket (commute_lie hc hg) (commute_lie hc hX)]
      simpa only [neg_sub] using U.neg_mem (commutator_mem_of_normalizes hn hX hu)
    have hf := GradeProjection.off_mem_of_bracket_mem hb hT he
    have hp := GradeProjection.sub_off_mem_parabolic V.weight V.label hb (sandwich E E X)
    have hh := (lowerCoordinates_eq_zero_iff _ _ _ (isUnit_iff_ne_zero.mpr hb)).mpr hp
    rw [map_sub,sub_eq_zero] at hh
    exact ⟨_,hf,hh.symm⟩
  unfold supportRank
  rw [rank_eq_finrank_lowerCoordinates _ hb,rank_eq_finrank_lowerCoordinates _ hb]
  exact_mod_cast Submodule.finrank_mono hmap

end
end ZilberPink.Fuchsian.CurveSymmetry
