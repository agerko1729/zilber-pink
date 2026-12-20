import ZilberPink.IrredFactorsList
import ZilberPink.IrredFactorsShort
import ZilberPink.PointExcessComplex

/-!
# A bounded number of rationally irreducible factors suffices on each complex principal open
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation SpinSweep
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open PointExcess

/-- Test each list on the whole principal open. Each member is full and
irreducible over the rationals. No full-period-rank condition on the sum. -/
def ComplexTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let A := AffinePrincipal.obj p hp
    ∀ (z : A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup → K.length ≤ 2 * (d+1) →
      (∀ T ∈ K, Factor (B:=A) z T) → (d:ℤ) < (sum K).V.data.a (whole A.X) →
      ¬ PointExcess.Dense False (sum K).V (whole A.X) 1

theorem dimension_lt {arith : Prop} {Y : Subvariety B.X} (h : PointExcess.Dense arith V Y 1) :
    sdim Y < V.data.a Y := by
  obtain ⟨x,_,_,hh⟩ := h.nonempty
  have h₀ : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
  rw [Variation.source_defect_sdim] at hh
  omega

theorem analytic_iff_complex : AnalyticZilberPink ↔ ComplexTest := by
  constructor
  · intro h d p hp A z K _ _ _ _ _
    have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
    exact not_dense_of_finite ((zilberPink_iff_numerical_nondensity.mp hZ).finiteOptima A (sum K).V)
  intro h
  apply (PointExcess.analyticZilberPink_iff (smallOnRays_const 0)).mpr
  intro d p hp A W hm hr hd _ hh
  obtain ⟨z,hf,hs,_⟩ := hm
  obtain ⟨L,hL,_,he⟩ := decompose (B:=A) W hf (hs z) (by omega)
  have h₁ : PointExcess.Dense False (sum L).V (whole A.X) 1 :=
    (hh.mono (by unfold threshold;omega)).orbit (fun Y => (he.orbit Y).symm)
  have ha : sdim (whole A.X) = d := AffinePrincipal.dimension p hp
  obtain ⟨K,hk,hl,hn,hK⟩ := short_dense L ha.le h₁
  exact h d p hp z K hd hk hn (fun _ h' => hL _ (hl h')) (ha ▸ dimension_lt hK) hK

end
end ZilberPink.Coordinates.IrreducibleFactors
