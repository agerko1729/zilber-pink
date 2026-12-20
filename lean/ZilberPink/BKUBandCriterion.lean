import ZilberPink.BKURelativeBands
import ZilberPink.BKUJetConverse
import ZilberPink.BKUOptimumBands

/-!
# Finiteness and descent under the relative interior test
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart

variable {d r : ℕ} {p : Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r} {z : (obj p hp).X} {γ : PathChoice z} {Y : Subvariety (obj p hp).X}

/-- The height test may instead use one generic mark per arithmetic
optimum. It then does not measure lower-rank points inside an optimum. -/
def OptimumTest (V : Variation (obj p hp).M r) (γ : PathChoice z) (Y : Subvariety (obj p hp).X) : Prop :=
  V.OptimumJetPatches Y ∧ V.OptimumBands (Y : Set _) ∧ ChosenEscapeTest V γ (Y : Set _)

theorem ControlledPaths.finite_descent_of_optimumTest (hγ : ControlledPaths V γ)
    (ha : ArithmeticProjection.Algebraic p) (hw : V.weight = 0)
    (hY : Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set _)) (h : OptimumTest V γ Y) :
    FiniteWith V.data.e (fun Z => Chow.DefinedOverAlgebraics (obj p hp).M.chow (Z : Set _)) (Y : Set _) :=
  ModelObj.finite_descent_of_optimum_patches (stable p ha hp) hY h.1 (h.2.1.witnesses hw)
    (hγ.motionEscapeTest ha h.2.2)

/-- Given arithmetic charts, all three estimates together are necessary
and sufficient for finiteness and descent on this input. -/
theorem ControlledPaths.optimumTest_iff (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    (hw : V.weight = 0) (hY : Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set _)) :
    OptimumTest V γ Y ↔ V.HasArithmeticCharts (Y : Set _) ∧
      FiniteWith V.data.e (fun Z => Chow.DefinedOverAlgebraics (obj p hp).M.chow (Z : Set _)) (Y : Set _) := by
  refine ⟨fun h => ⟨h.1.charts,hγ.finite_descent_of_optimumTest ha hw hY h⟩,?_⟩
  rintro ⟨hc,h⟩
  let B := obj p hp
  have hj := hc.optimumJets B.smooth (stable p ha hp) h
  have hf := h.1
  have he := Variation.optima_eq_of_descent B.smooth h.2
  rw [he] at hf
  refine ⟨hj,V.optimumBands_of_finite (stable p ha hp) hf,?_⟩
  obtain ⟨N,hN⟩ := (hf.image B.M.chartCost).bddAbove
  unfold ChosenEscapeTest
  dsimp only
  intro Z hz hc
  have h : B.M.chartCost (Z N) ≤ N := hN (mem_image_of_mem _ (hz N))
  have ht : N+2 ≤ B.M.chartCost (Z N) := hc N
  omega

theorem ControlledPaths.optimumTest_of_bands (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    (hw : V.weight = 0) (hY : Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set _))
    (h : RelativeBands V γ Y) : OptimumTest V γ Y :=
  (hγ.optimumTest_iff ha hw hY).mpr ⟨(h.2.1.optima hY).charts,hγ.finite_descent_of_bands ha hw hY h⟩

end AffinePrincipal

end
end ZilberPink.Coordinates
