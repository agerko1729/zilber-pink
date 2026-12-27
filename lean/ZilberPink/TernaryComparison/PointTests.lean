import ZilberPink.ModelConjugation.PointDegree
import ZilberPink.TernaryComparison.ArithmeticTests
import ZilberPink.GradingProjectorOptima

/-!
# Testing algebraic points of arithmetic ternary systems

Polynomial growth is allowed for the height of a containing
group, with the rank cap determined by the optimal locus.
The uniform projector test requires just excessive rank loss
at the individual point, without using optimal loci.
-/

namespace ZilberPink.Coordinates

open Set AffinePrincipal SpinProduct ModelConjugation
noncomputable section

namespace RankOneProducts

def ArithmeticTernaryPointHeightTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    let A := obj p hp
    ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
      ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
        PointGroupHeight.PolynomialBound (B := A) V (optima V.data.e (inside (Y : Set A.X)))

def FrozenTernaryPointHeightTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    let A := obj p hp
    ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
      ∀ c : A.X, A.M.AlgebraicPoint c →
        let W := V.frozenPair c
        PointGroupHeight.PolynomialBound (B := A) W (optima W.data.e (inside (whole A.X : Set A.X)))

/-- One uniform clearing bound for a proper filtered rank at
arithmetic points of excessive loss. -/
def FrozenTernaryPointProjectorTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    let A := obj p hp
    ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
      ∀ c : A.X, A.M.AlgebraicPoint c →
        let W := V.frozenPair c
        ∃ N : ℕ, ∀ x : A.X, A.M.AlgebraicPoint x → W.pointOrbitRank x < W.data.e (whole A.X) →
          GradingProjector.Cert (M := A) W x N (W.data.a (whole A.X) - 1)

theorem arithmetic_degree_iff_point_height : ArithmeticTernaryDegreeTest ↔ ArithmeticTernaryPointHeightTest := by
  have e {A : ModelObj} {r : ℕ} (V : Variation A.M r) (ht : FullTernary (A := A) V)
      (ha : A.M.StableOverAlgebraics) (Y : Subvariety A.X)
      (hy : Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X)) :=
    PointGroupHeight.absolute_iff_points (invariant_ternary (B := A) (V := V)
      (by obtain ⟨z, D, h, _⟩ := ht;exact ⟨z, D, h⟩)) ha (ht.arithmetic ha) Y hy
  constructor
  · intro h d p hp ha A r V hw ht Y hy
    exact (e V ht (stable p ha hp) Y hy).mp (h d p hp ha r V hw ht Y hy)
  intro h d p hp ha A r V hw ht Y hy
  exact (e V ht (stable p ha hp) Y hy).mpr (h d p hp ha r V hw ht Y hy)

theorem frozen_degree_iff_point_height : FrozenTernaryDegreeTest ↔ FrozenTernaryPointHeightTest := by
  have e {A : ModelObj} {r : ℕ} (V : Variation A.M r) (ht : FullTernary (A := A) V)
      (ha : A.M.StableOverAlgebraics) (c : A.X) (hc : A.M.AlgebraicPoint c) :=
    PointGroupHeight.absolute_iff_points (invariant_ternary (frozen_ternary_arithmetic ht ha hc).1)
      ha (frozen_ternary_arithmetic ht ha hc).2 (whole A.X) A.M.definedOverAlgebraics_univ
  constructor
  · intro h d p hp ha A r V hw ht c hc
    exact (e V ht (stable p ha hp) c hc).mp (h d p hp ha r V hw ht c hc)
  intro h d p hp ha A r V hw ht c hc
  exact (e V ht (stable p ha hp) c hc).mpr (h d p hp ha r V hw ht c hc)

theorem frozen_iff_point_projector : FrozenTernaryTest ↔ FrozenTernaryPointProjectorTest := by
  constructor
  · intro h d p hp ha A r V _ ht c hc W
    have hb := stable p ha hp
    have hf := h.finiteOptima hb (frozen_ternary_arithmetic ht hb hc).1
    obtain ⟨N, hN⟩ := GradingProjector.uniform_of_optima (B := A) (V := W) (Y := whole A.X)
      _ Subset.rfl (hf _ (whole A.X).isClosed)
    refine ⟨N, fun x _ hx => (hN x (le_whole _)).mono le_rfl ?_⟩
    rw [Variation.source_defect_sdim] at hx
    omega
  intro h d p hp ha r V hw ht c hc
  let A := obj p hp
  let W := V.frozenPair c
  let T := {x : A.X | A.M.AlgebraicPoint x ∧ W.pointOrbitRank x < W.data.e (whole A.X)}
  obtain ⟨N, hN⟩ := h d p hp ha r V hw ht c hc
  have hb : GradingProjector.Bound (B := A) W (whole A.X) T := ⟨N, fun x hx => hN x hx.1 hx.2⟩
  exact ⟨closure T, isClosed_closure, hb.nonDense (subset_univ _), fun x _ hx hd =>
    subset_closure ⟨((stable p ha hp).singleton_iff_algebraicPoint x).mp hx, hd⟩⟩

end RankOneProducts

namespace BKU
open RankOneProducts

theorem ternaryConjecture_iff_arithmetic_point_height : TernaryConjecture ↔ ArithmeticTernaryPointHeightTest :=
  ternaryConjecture_iff_arithmetic_degree.trans arithmetic_degree_iff_point_height

theorem ternaryConjecture_iff_frozen_point_height : TernaryConjecture ↔ FrozenTernaryPointHeightTest :=
  ternaryConjecture_iff_frozen_degree.trans frozen_degree_iff_point_height

theorem ternaryConjecture_iff_frozen_point_projector : TernaryConjecture ↔ FrozenTernaryPointProjectorTest :=
  ternaryConjecture_iff_frozenTernaryTest.trans frozen_iff_point_projector

end BKU
end
end ZilberPink.Coordinates

/-! The polynomial point tests with Lie projector denominators. -/

namespace ZilberPink.Coordinates

open Set AffinePrincipal SpinProduct
noncomputable section

namespace RankOneProducts

def ArithmeticTernaryPointDegreeTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    let A := obj p hp
    ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
      ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
        PointGroupHeight.PolynomialProjectors (B := A) V (optima V.data.e (inside (Y : Set A.X)))

def FrozenTernaryPointDegreeTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    let A := obj p hp
    ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
      ∀ c : A.X, A.M.AlgebraicPoint c →
        let W := V.frozenPair c
        PointGroupHeight.PolynomialProjectors (B := A) W (optima W.data.e (inside (whole A.X : Set A.X)))

end RankOneProducts

namespace BKU
open RankOneProducts

theorem ternaryConjecture_iff_arithmetic_point_degree : TernaryConjecture ↔ ArithmeticTernaryPointDegreeTest := by
  rw [ternaryConjecture_iff_arithmetic_point_height]
  constructor
  · intro h d p hp ha A r V hw ht Y hy
    exact (PointGroupHeight.polynomial_iff_projectors (B := A) V _).mp (h d p hp ha r V hw ht Y hy)
  intro h d p hp ha A r V hw ht Y hy
  exact (PointGroupHeight.polynomial_iff_projectors (B := A) V _).mpr (h d p hp ha r V hw ht Y hy)

theorem ternaryConjecture_iff_frozen_point_degree : TernaryConjecture ↔ FrozenTernaryPointDegreeTest := by
  rw [ternaryConjecture_iff_frozen_point_height]
  constructor
  · intro h d p hp ha A r V hw ht c hc W
    exact (PointGroupHeight.polynomial_iff_projectors (B := A) W _).mp (h d p hp ha r V hw ht c hc)
  intro h d p hp ha A r V hw ht c hc W
  exact (PointGroupHeight.polynomial_iff_projectors (B := A) W _).mpr (h d p hp ha r V hw ht c hc)

end BKU
end
end ZilberPink.Coordinates
