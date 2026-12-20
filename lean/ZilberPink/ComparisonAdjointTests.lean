import ZilberPink.ComparisonAdjointCharacters
import ZilberPink.ComparisonTraceRational

/-!
# Point measurements supplied by varying sources

The source systems may vary over a nonmeagre set of fibers.
Each source comes with its own height estimate on the
entire exceptional point set of the input. Only one of
these estimates will be needed for the target.
-/

namespace ZilberPink.Coordinates

open Set EndHodge AffinePrincipal
noncomputable section

namespace Variation

variable {S : ModelObj} {r s l : ℕ} {V : Variation S.M r} {W : Variation S.M s}
    {z : S.X} {F : IntegralEmbedding (s*s) l}

theorem generic_height_of_nonmeagre (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x}))
    (B : (W.based S.smooth z).endomorphisms.Subsystem F) (hb : F.space = lieSubspace (W.rational_genericGroup S.smooth z))
    (u : S.X) :
    ∃ d : ℕ, ∀ (Z : Subvariety S.X) (t : V.GenericMark u Z), B.variation.intrinsicHeight Z ≤ (2+t.height)^d :=
  intrinsic_of_end_quotient S.smooth (generic_end_quotient_of_nonmeagre h B hb) u

theorem finite_descent_of_nonmeagre (hS : S.M.StableOverAlgebraics) {A : Set S.X} (hA : Chow.DefinedOverAlgebraics S.M.chow A)
    (B : (W.based S.smooth z).endomorphisms.Subsystem F) (hb : F.space = lieSubspace (W.rational_genericGroup S.smooth z))
    (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x}))
    (hv : V.MarkedPointBits (A ∩ {x | W.pointOrbitRank x + 2 ≤ W.data.a (whole S.X)}))
    (hj : B.variation.HasDropJetPatches A) (he : S.MotionEscapeTest B.variation A) :
    (optima W.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima W.data.e (inside A), Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X) := by
  have ho := B.generic_orbit hb
  have hp : B.variation.pointOrbitRank = W.pointOrbitRank := by
    letI := S.M.t1
    funext x
    rw [← W.domain_point x,← B.variation.domain_point x,ho]
  have hd : B.variation.data.e = W.data.e := funext fun Y => congrArg (· - sdim Y) (congrFun ho Y)
  rw [← hd]
  apply ModelObj.finite_descent_of_displaced_jets hS hA hj _ he
  apply HasPointHeightWitnesses.of_orbit_drop hS hA
  rw [hp,ho]
  exact hv.witnesses (generic_height_of_nonmeagre h B hb)

end Variation

theorem rationalPointTest_of_nonmeagre_measurements
    (h : ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
      let B := obj (rationalMap d q) (rationalMap_ne hq)
      ∀ (s : ℕ) (W : Variation B.M s), W ∈ B.movingRepresentatives s →
      ∀ A, Chow.DefinedOverAlgebraics B.M.chow A →
        (∃ (z : B.X) (D : W.MonodromySplit B.smooth z),
          D.moving.variation.HasDropJetPatches A ∧ B.MotionEscapeTest D.moving.variation A) ∧
        let P := fun r (V : Variation B.M r) => V.MarkedPointBits (A ∩ {y | W.pointOrbitRank y + 2 ≤ W.data.a (whole B.X)})
        (∃ (r : ℕ) (V : Variation B.M r), P r V ∧ ¬ IsMeagre (B.M.value ⁻¹' {x | V.RepresentsAt W x})) ∨
          ¬ IsMeagre (B.M.value ⁻¹' {x | W.movingRepresentedAt P x})) :
    RationalPointTest := by
  apply RationalWholeTest.pointTest
  apply rationalWholeTest_iff_representatives.mpr
  intro d q hq B s W hW
  have hB : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
  obtain ⟨u,hu,_⟩ := (B.movingRepresentatives_subset s hW).2.2.2.2.2
  apply (W.arithmeticOptimaFinite_iff_drops hB).mp
  intro A hA
  obtain ⟨⟨z,D,hj,he⟩,hh⟩ := h d q hq s W hW A hA
  obtain ⟨_,_,hv,ht⟩ := hh.elim id Variation.exists_fixed_source
  have hg : D.E.space = lieSubspace (W.rational_genericGroup B.smooth z) :=
    D.monodromy.trans (congrArg subspace (hu.at_point z))
  exact (Variation.finite_descent_of_nonmeagre hB hA D.moving hg ht hv hj he).1

end
end ZilberPink.Coordinates
