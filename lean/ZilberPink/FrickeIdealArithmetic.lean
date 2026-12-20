import ZilberPink.FrickeIdealSimple
import ZilberPink.FrickeIdealLie
import ZilberPink.FrickeIdealDecomposition
import ZilberPink.FrickeBlockArithmetic
import ZilberPink.GroupRigidityKilling
import ZilberPink.GroupRigidityFixed

/-!
# The arithmetic connection when small simple moving ideals are preserved
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine Set Matrix Module FrickeIdeal
noncomputable section

local notation "P" => Fricke.points
variable {r : ℕ} {V : Variation (model P) r} {z : Space P}
  (D : V.MonodromySplit (smooth P) z) (x : Space P)

def InvariantSmallIdeals : Prop :=
  ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J → finrank ℂ (D.idealCoordinates J) ≤ 7 ∧
    ∀ e ∈ D.moving.variation.monodromyGroup x, MapsTo e.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J)

variable {D x} in
theorem InvariantSmallIdeals.description (h : InvariantSmallIdeals D x) :
    Nonempty (FrickeBlock.Description
      (RationalChange.l '' (D.moving.variation.monodromyGroup x : Set (RationalChange D.s)))) := by
  let W := D.moving.variation
  let G := RationalChange.l '' (W.monodromyGroup x : Set (RationalChange D.s))
  let B := D.E.killing ℂ
  have hs : B.IsSymm := ⟨fun v w => Matrix.trace_mul_comm (D.E.adjointMap ℂ v) (D.E.adjointMap ℂ w)⟩
  have he : ∀ T ∈ G, ∀ v w, B (T.mulVec v) (T.mulVec w) = B v w := by
    rintro _ ⟨e,he,rfl⟩
    exact GroupRigidity.killing_invariant D (GroupRigidity.monodromy_preserves_bracket D x (mem_matrixClosure _ he))
  obtain ⟨n,J,hj,ht,ho⟩ := ideal_decomposition D
  letI := D.isSemisimple_movingLie ℂ
  have hd (i) : finrank ℂ (D.idealCoordinates (J i)) ≤ 3 := by
    letI := LieAlgebra.IsSemisimple.isSimple_of_isAtom (J i) (hj i)
    have he : finrank ℂ (D.idealCoordinates (J i)) = finrank ℂ (J i) := by
      rw [Variation.MonodromySplit.idealCoordinates,Submodule.comap_equiv_eq_map_symm]
      exact (D.movingLieEquiv ℂ).symm.finrank_map_eq _
    rw [he]
    exact simple_dimension (J i) (he ▸ (h _ (hj i)).1)
  have hi (i T) (hT : T ∈ G) : MapsTo T.mulVec (D.idealCoordinates (J i)) (D.idealCoordinates (J i)) := by
    obtain ⟨e,he,rfl⟩ := hT
    exact (h _ (hj i)).2 e he
  exact exists_description hs (D.nondegenerate_killing ℂ) he _ ht ho hd hi

theorem ArithmeticConnection.three_point_ideals (hx : IsAlgebraic ℚ (planePoint x).val)
    (h : InvariantSmallIdeals D x) : ArithmeticConnection V := by
  let W := D.moving.variation
  obtain ⟨L⟩ := h.description
  exact (ArithmeticConnection.iff_moving D algebraic_zero_one).mpr (three_point_blocks W (planePoint x) hx L)

theorem ArithmeticConnection.three_point_no_permutation (hx : IsAlgebraic ℚ (planePoint x).val) (h : D.s ≤ 7)
    (hi : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J → ∀ e ∈ D.moving.variation.monodromyGroup x,
      MapsTo e.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J)) : ArithmeticConnection V := by
  apply three_point_ideals D x hx
  intro J hj
  have hd := (D.idealCoordinates J).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hd
  exact ⟨hd.trans h,hi J hj⟩

end
end ZilberPink.Fuchsian
