import ZilberPink.IrredFactorsExcess
import ZilberPink.PointExcessTest

/-!
# The arithmetic point test with at most twice the dimension plus two irreducible factors
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation SpinSweep
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open AffinePrincipal PointExcess ModelObj

def ArithmeticTest : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0), let A := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (z : A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup → K.length ≤ 2 * (d+1) →
      (∀ T ∈ K, Factor (B:=A) z T) → (d:ℤ) < (sum K).V.data.a (whole A.X) →
      ¬ PointExcess.Dense True (sum K).V (whole A.X) 1

theorem arithmetic_iff : RationalSweep.ArithmeticTest ↔ ArithmeticTest := by
  constructor
  · intro h d q hq A _ K _ _ _ _ _
    have ht := h.drops (CMSweep.stable_open q hq) (sum K).V (whole A.X) A.M.definedOverAlgebraics_univ
    exact not_dense_iff.mpr ((RationalSweep.zero_iff _ _).mp ((RationalSweep.bound_iff _ _).mpr ht 0))
  intro h
  apply (PointExcess.arithmeticTest_iff (smallOnRays_const 0)).mpr
  intro d q hq A V z hf hr _ hv _ hd _ Y hy he
  have hY : Y = whole A.X := hy.2.2 trivial
  subst Y
  have h₁ : PointExcess.Dense True V.V (whole A.X) 1 := he.mono (by unfold threshold;omega)
  obtain ⟨K,hK,hn,hk,hq'⟩ := dense_factors (B:=A) (U:=V) hf (hr z) (by omega) (by omega) h₁
  have ha : sdim (whole A.X) = d := dimension _ _
  exact h d q hq z K hd hK (by omega) hk (ha ▸ dimension_lt hq') hq'

end
end ZilberPink.Coordinates.IrreducibleFactors
