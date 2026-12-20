import ZilberPink.DisjointCuspTests

/-!
# Exact residual tests for curves in every ordinary modular power

In the cube one only tests arithmetic points of arithmetic curves.
In the fourth power one tests disjoint matches only when the
arithmetic envelope has dimension at most two.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Coordinates Factors ModelObj TriangleCusp AffineLine
noncomputable section

def CurveFiniteness : Prop :=
  ∀ (k : ℕ) (Y : Subvariety (power k).X), sdim Y ≤ 1 → (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite

def ArithmeticTriples : Prop :=
  ∀ Y : Subvariety (power 3).X, sdim Y = 1 → (joint 3).V.data.a Y = 3 →
    Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X) → (joint 3).V.BoundsArithmeticPoints Y

def RemainingPairs : Prop :=
  ∀ Y : Subvariety (power 4).X, sdim Y = 1 → (joint 4).V.data.a Y = 4 →
    sdim ((stable 4).envelope Y) ≤ 2 → (coincidences Y).Finite

theorem finite_three (h : ArithmeticTriples) (Y : Subvariety (power 3).X) (hd : sdim Y ≤ 1)
    (ha : (joint 3).V.data.a Y = 3) : (optima (joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  by_cases he : sdim Y = 1
  swap
  · exact finite_of_dim_lt_one (joint 3).V (by omega)
  by_cases hy : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X)
  · exact (ordinary_finite_iff_arithmeticPoints 3 Y ha.le).mpr (h Y he ha hy)
  exact cube_finite_nonarithmetic Y hy

theorem finite_four (h : RemainingPairs) (Y : Subvariety (power 4).X) (hd : sdim Y ≤ 1)
    (ha : (joint 4).V.data.a Y = 4) : (coincidences Y).Finite := by
  by_cases he : sdim Y = 1
  swap
  · exact finite_pairs_of_finite hd ha (finite_of_dim_lt_one (joint 4).V (by omega))
  by_cases hh : sdim ((stable 4).envelope Y) ≤ 2
  · exact h Y he ha hh
  exact finite_pairs_of_finite hd ha (ordinary_finite_curve 4 Y hd (by omega))

theorem finite_regular_curve {I : Type} [Finite I] {S : ModelObj} {f : I → S.X → Space twice}
    {W : WeightedVariation S.M 1} (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    {Y : Subvariety S.X} (hd : sdim Y ≤ 1) (h₃ : ArithmeticTriples) (h₄ : RemainingPairs) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite :=
  finite_curve_of_tests P hf hd
    (fun e => finite_three h₃ _ (((select_regular hf e).sdim_imageClosure_le Y).trans hd))
    (fun e => finite_four h₄ _ (((select_regular hf e).sdim_imageClosure_le Y).trans hd))

theorem curveFiniteness_iff : CurveFiniteness ↔ ArithmeticTriples ∧ RemainingPairs := by
  constructor
  · intro h
    exact ⟨fun Y hd _ _ => (Variation.boundsDrops_of_finite (h 3 Y hd.le)).arithmeticPoints,
      fun Y hd ha _ => finite_pairs_of_finite hd.le ha (h 4 Y hd.le)⟩
  rintro ⟨h₃,h₄⟩ k Y hd
  exact finite_regular_curve (standardParameters.power origin line k) (external_regular origin line k regular_axis_gain)
    hd h₃ h₄

end
end ZilberPink.Legendre.DisjointCusp
