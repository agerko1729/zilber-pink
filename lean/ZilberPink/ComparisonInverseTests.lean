import ZilberPink.ComparisonInverseFinite
import ZilberPink.ComparisonInverseBits
import ZilberPink.ComparisonGraphSources

/-!
# Comparing measurements for the rational point test

The jet and escape tests are made on the full target.
The bit estimate can be made on another variation related
by loop matrices or pointwise Hodge representations.
-/

namespace ZilberPink.Coordinates

open Set AffinePrincipal IntegralImages
noncomputable section

variable {S : ModelObj} {s : ℕ} {W : Variation S.M s} {A : Set S.X}

namespace Variation

theorem MarkedPointBits.of_moving_representations (hS : S.M.StableOverAlgebraics)
    (h : ¬ IsMeagre (S.M.value ⁻¹' {x | W.movingRepresentedAt (fun _ V => V.MarkedPointBits A) x})) :
    W.MarkedPointBits A := by
  obtain ⟨_,_,hv,hr⟩ := exists_local_source h
  exact hv.representation hS hr

theorem finite_descent_of_exceptional_bits (hS : S.M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics S.M.chow A)
    (hb : W.MarkedPointBits (A ∩ {x | W.pointOrbitRank x+2 ≤ W.data.a (whole S.X)}))
    (hj : W.HasDropJetPatches A) (he : S.MotionEscapeTest W A) :
    (optima W.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima W.data.e (inside A), Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X) := by
  refine S.finite_descent_of_displaced_jets hS hA hj (HasPointHeightWitnesses.of_orbit_drop hS hA (hb.witnesses ?_)) he
  intro z
  obtain ⟨c,hc⟩ := W.intrinsicHeight_le_mark S.smooth z
  refine ⟨c+1,fun Z t => (hc Z t).trans ?_⟩
  apply le_trans _ (mul_pow_le (by omega) c 1)
  rw [pow_one]
  exact Nat.mul_le_mul_left c (Nat.le_add_left ..)

end Variation

theorem rationalPointTest_of_full_measurements
    (h : ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
      let B := obj (rationalMap d q) (rationalMap_ne hq)
      ∀ (s : ℕ) (W : Variation B.M s), W ∈ B.movingRepresentatives s →
      ∀ A, Chow.DefinedOverAlgebraics B.M.chow A →
        W.HasDropJetPatches A ∧ B.MotionEscapeTest W A ∧
        let P := fun r (V : Variation B.M r) => V.MarkedPointBits (A ∩ {y | W.pointOrbitRank y+2 ≤ W.data.a (whole B.X)})
        (∃ (r : ℕ) (V : Variation B.M r), P r V ∧
          ((∃ z F, V.LoopMap W z F) ∨ ¬ IsMeagre (B.M.value ⁻¹' {x | V.RepresentsAt W x}))) ∨
        ¬ IsMeagre (B.M.value ⁻¹' {x | W.movingRepresentedAt P x})) : RationalPointTest := by
  apply RationalWholeTest.pointTest
  apply rationalWholeTest_iff_representatives.mpr
  intro d q hq B s W hW
  have hB : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
  obtain ⟨u,hu,_⟩ := (B.movingRepresentatives_subset s hW).2.2.2.2.2
  apply (W.arithmeticOptimaFinite_iff_drops hB).mp
  intro A hA
  obtain ⟨hj,he,hh⟩ := h d q hq s W hW A hA
  have hb : W.MarkedPointBits (A ∩ {y | W.pointOrbitRank y+2 ≤ W.data.a (whole B.X)}) := by
    rcases hh with ⟨r,V,hv,hm⟩ | hm
    · rcases hm with ⟨z,F,hz⟩ | hr
      · exact hv.of_loopMap hB (hu.at_point z) hz
      exact hv.of_nonmeagre hB hr
    exact .of_moving_representations hB hm
  exact (Variation.finite_descent_of_exceptional_bits hB hA hb hj he).1

end
end ZilberPink.Coordinates
