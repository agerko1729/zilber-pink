import ZilberPink.EllipticFieldLines
import ZilberPink.EllipticFieldGraph
import ZilberPink.ComparisonMovingRank
import ZilberPink.EllipticModularRanks
import ZilberPink.CMParameterIndex

/-!
# Equivariance of modular invariants and of the orbit rank

Only the invariant is conjugated. A field automorphism
need not map a period in the upper half-plane back into it.
-/

namespace ZilberPink.Coordinates.EllipticField

open Set AffinePrincipal Legendre Factors
noncomputable section
variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) (hB : AlgebraicLines B)
    (U : UpperCharts B.M) (hn : ¬ ∃ c, ∀ x, U.jValue x = c)

include hb hB hn in
theorem arithmetic_graph :
    Chow.DefinedOverAlgebraics (B.M.segre (AffineLine.model ∅)).chow (B.M.scalarGraph U.jValue) :=
  hb.scalarGraph_of_algebraic_values (U.isClosed_jValue_graph B.smooth)
    (IsogenyHeight.continuous_jValue U B.smooth) (algebraic_value hb hB U hn)

include hB hn in
theorem invariant_act (σ : ArithmeticAut) (x : B.X) : U.jValue (hb.act σ x) = σ (U.jValue x) :=
  hb.commutes_of_algebraic_values (U.isClosed_jValue_graph B.smooth)
    (IsogenyHeight.continuous_jValue U B.smooth) (algebraic_value hb hB U hn) σ x

theorem principal_arithmetic_graph {d : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0)
    (ha : PrimeChart.ArithmeticProjection.Algebraic p) (T : UpperCharts (obj p hp).M)
    (hT : ¬ ∃ c, ∀ x, T.jValue x = c) :
    Chow.DefinedOverAlgebraics ((obj p hp).M.segre (AffineLine.model ∅)).chow ((obj p hp).M.scalarGraph T.jValue) :=
  arithmetic_graph (stable p ha hp) (principal_lines p hp ha) T hT

variable {I : Type}

private theorem classes_of_values {u t : I → ℂ} (hu : ∀ i, 0 < (u i).im) (ht : ∀ i, t i ∉ twice)
    (he : ∀ i, Delta.J (u i) + 768 = jInvariant (t i)) : classes u = parameterClasses t := by
  have hv (i : I) : t i ∈ (Patch.pick (t i)).region := by
    have hi : t i ≠ 0 ∧ t i ≠ 1 := by simpa only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] using ht i
    exact Patch.covers hi.1 hi.2
  rw [← classes_periods _ ht]
  exact classes_eq_of_J_eq hu (fun i => (Patch.pick (t i)).positive_value (hv i))
    (fun i => add_right_cancel ((he i).trans (Delta.J_patch _ (hv i)).symm))

theorem classes_conjugate (σ : ℂ ≃+* ℂ) {u v : I → ℂ}
    (hu : ∀ i, 0 < (u i).im) (hv : ∀ i, 0 < (v i).im)
    (he : ∀ i, Delta.J (v i) + 768 = σ (Delta.J (u i) + 768)) : classes v = classes u := by
  choose t h₀ h₁ ht using fun i => exists_jInvariant (Delta.J (u i) + 768)
  have hh (i : I) : t i ∉ twice := by simp [twice,h₀ i,h₁ i]
  have hl (i : I) : (σ ∘ t) i ∉ twice := by
    have hi : σ (t i) ≠ 1 := fun h => h₁ i (σ.injective (h.trans (map_one σ).symm))
    simp [twice,h₀ i,hi]
  rw [classes_of_values hu hh (fun i => (ht i).symm),classes_of_values hv hl]
  · exact parameterClasses_conjugate t hh σ
  intro i
  rw [he,← ht i,map_jInvariant]
  rfl

end
end ZilberPink.Coordinates.EllipticField
