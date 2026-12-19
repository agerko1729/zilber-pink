import ZilberPink.AALCurveProjection
import ZilberPink.PGAmbientGraph
import ZilberPink.SPArithmetic
import ZilberPink.EquationsDescent

/-!
# Arithmetic equations for the graph of the curve in the base
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}

theorem RegularInCharts.definedOverAlgebraics_graph (hf : N.RegularInCharts M f)
    (hN : N.StableOverAlgebraics) (hM : M.StableOverAlgebraics)
    (he : ∀ σ y, f (hN.act σ y) = hM.act σ (f y)) :
    Chow.DefinedOverAlgebraics (N.segre M).chow {u : N.Product M | f u.fst = u.snd} := by
  let Z := {u : N.Product M | f u.fst = u.snd}
  let h := N.stableOverAlgebraics_segre M hN hM
  have hc : IsClosed Z := (hf.comp (N.regular_fst M)).isClosed_equalizer (N.regular_snd M)
  apply (h.definedOverAlgebraics_iff_invariant hc).mpr
  intro σ
  have hi (u : N.Product M) : h.act σ u ∈ Z ↔ u ∈ Z := by
    rw [N.act_segre M hN hM]
    change f (hN.act σ u.fst) = hM.act σ u.snd ↔ f u.fst = u.snd
    rw [he,(hM.act σ).injective.eq_iff]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact (hi u).mpr hu
  intro u hu
  obtain ⟨v,rfl⟩ := (h.act σ).surjective u
  exact ⟨v,(hi v).mp hu,rfl⟩

theorem SurjectiveCurve.Arithmetic.graph {A : M.SurjectiveCurve} {hM : M.StableOverAlgebraics}
    (h : A.Arithmetic hM) :
    Chow.DefinedOverAlgebraics (A.C.M.segre M).chow {u : A.C.M.Product M | A.f u.fst = u.snd} :=
  A.regular.definedOverAlgebraics_graph h.proj.stable hM h.commutes

theorem StableOverAlgebraics.chart_algebraic (h : M.StableOverAlgebraics) {x : X} (hx : M.AlgebraicPoint x)
    {j : Fin n} (hj : M.rep x j ≠ 0) (i : Fin n) : IsAlgebraic ℚ (M.chart j x i) := by
  apply algebraic_of_finite_orbit
  apply (finite_singleton (M.chart j x i)).subset
  rintro _ ⟨σ,rfl⟩
  have he := (h.chart_act σ hj).2
  rw [h.act_of_algebraicPoint σ hx] at he
  exact congrFun he.symm i

end ZilberPink.Coordinates.ProjectiveModel
