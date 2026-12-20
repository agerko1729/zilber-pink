import ZilberPink.ComparisonTraceFinite
import ZilberPink.ComparisonTracePoints
import ZilberPink.PointMotionEscape
import ZilberPink.RationalPowerRepresentatives
import ZilberPink.RationalPointSystem

/-!
# Measuring exceptional points on finitely many rational base systems

For each input the jet tests may use the moving adjoint of
a variation with the same loop traces. The point estimate
may use any source of a linear comparison of loop matrices.
No powers of the chosen base occur in this criterion.
-/

namespace ZilberPink.Coordinates

open Set AffinePrincipal
noncomputable section

namespace ModelObj

variable (B : ModelObj) {r s t : ℕ} {V : Variation B.M r} {W : Variation B.M s}
    {T : Variation B.M t} {z : B.X} {F : Mat r →ₗ[ℂ] Mat t} {A : Set B.X}

theorem finite_descent_of_loopMap (hB : B.M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hW : W.FullMonodromyLie B.smooth z) (he : W.EqualLoopTraces T) (D : T.MonodromySplit B.smooth z)
    (h : V.LoopMap T z F) (hb : V.MarkedPointBits (A ∩ {x | W.pointOrbitRank x + 2 ≤ W.data.a (whole B.X)}))
    (hj : D.moving.variation.HasDropJetPatches A) (ha : B.MotionEscapeTest D.moving.variation A) :
    (optima W.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima W.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  obtain ⟨E⟩ := W.exists_monodromySplit_smooth B.smooth z
  have ho := (he.moving_orbit E D).symm.trans (hW.moving_orbit E)
  have hp : D.moving.variation.pointOrbitRank = W.pointOrbitRank := by
    letI := B.M.t1
    funext x
    rw [← W.domain_point x,← D.moving.variation.domain_point x,ho]
  have hd : D.moving.variation.data.e = W.data.e :=
    funext fun Y => congrArg (· - sdim Y) (congrFun ho Y)
  rw [← hd]
  apply finite_descent_of_displaced_jets hB hA hj _ ha
  apply h.moving_witnesses D hB hA
  rwa [hp,ho]

end ModelObj

theorem rationalPointTest_of_loop_measurements
    (h : ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
      let B := obj (rationalMap d q) (rationalMap_ne hq)
      ∀ (s : ℕ) (W : Variation B.M s), W ∈ B.movingRepresentatives s →
      ∀ A, Chow.DefinedOverAlgebraics B.M.chow A →
        ∃ (t : ℕ) (T : Variation B.M t) (z : B.X) (D : T.MonodromySplit B.smooth z),
          W.EqualLoopTraces T ∧ D.moving.variation.HasDropJetPatches A ∧ B.MotionEscapeTest D.moving.variation A ∧
          ∃ (r : ℕ) (V : Variation B.M r) (F : Mat r →ₗ[ℂ] Mat t), V.LoopMap T z F ∧
            V.MarkedPointBits (A ∩ {x | W.pointOrbitRank x + 2 ≤ W.data.a (whole B.X)})) :
    RationalPointTest := by
  apply RationalWholeTest.pointTest
  apply rationalWholeTest_iff_representatives.mpr
  intro d q hq B s W hW
  have hB : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
  obtain ⟨u,hu,_⟩ := (B.movingRepresentatives_subset s hW).2.2.2.2.2
  apply (W.arithmeticOptimaFinite_iff_drops hB).mp
  intro A hA
  obtain ⟨_,T,z,D,he,hj,ha,_,V,F,hF,hb⟩ := h d q hq s W hW A hA
  exact (B.finite_descent_of_loopMap hB hA (hu.at_point z) he D hF hb hj ha).1

end
end ZilberPink.Coordinates
