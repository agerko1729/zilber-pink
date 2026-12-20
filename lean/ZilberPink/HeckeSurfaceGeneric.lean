import ZilberPink.HeckeSurfaceTriples

/-!
# Finite optima with nonarithmetic triple projections

Only the three-slot projections whose closure has dimension
one and generic orbit rank three need to be tested.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Function Coordinates Factors ModelObj AffineLine TriangleCusp
noncomputable section
variable {I : Type} {S : ModelObj} {f : I → S.X → Space twice}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) {Y : Subvariety S.X}

def NonarithmeticTriples (Y : Subvariety S.X) : Prop :=
  ∀ e : Fin 3 → I, let C := (select_regular hf e).imageClosure Y
    (joint 3).V.data.a C = 3 → sdim C = 1 → ¬ Chow.DefinedOverAlgebraics (power 3).M.chow (C : Set (power 3).X)

theorem NonarithmeticTriples.four (h : NonarithmeticTriples hf Y) (e : Fin 4 → I)
    (ha : (joint 4).V.data.a ((select_regular hf e).imageClosure Y) = 4)
    (hd : sdim ((select_regular hf e).imageClosure Y) = 1) :
    ¬ Chow.DefinedOverAlgebraics (power 4).M.chow ((select_regular hf e).imageClosure Y : Set (power 4).X) := by
  intro he
  obtain ⟨r,hr,hr'⟩ := exists_triple hd ha
  have ht := (projection_regular r).imageClosure_defined (stable 4) (stable 3) (projection_act r) he
  rw [image_projection hf Y e r] at hr hr' ht
  exact h (e ∘ r) hr' hr ht

theorem NonarithmeticTriples.tests (h : NonarithmeticTriples hf Y) (hd : sdim Y ≤ 1) : TestsThree hf Y ∧ TestsFour hf Y := by
  constructor
  · intro e C ha
    have hc : sdim C ≤ 1 := ((select_regular hf e).sdim_imageClosure_le Y).trans hd
    by_cases he : sdim C = 1
    · exact cube_finite_nonarithmetic C (h _ ha he)
    exact finite_of_dim_lt_one (joint 3).V (by omega)
  intro e C ha
  have hc : sdim C ≤ 1 := ((select_regular hf e).sdim_imageClosure_le Y).trans hd
  by_cases he : sdim C = 1
  · exact finite_pairs_nonarithmetic hc ha (h.four hf e ha he)
  exact finite_pairs_of_finite hc ha (finite_of_dim_lt_one (joint 4).V (by omega))

theorem finite_curve_of_nonarithmetic_triples [Finite I] {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hd : sdim Y ≤ 1) (h : NonarithmeticTriples hf Y) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite :=
  finite_curve_of_tests P hf hd (h.tests hf hd).1 (h.tests hf hd).2

end
end ZilberPink.Legendre.DisjointCusp
