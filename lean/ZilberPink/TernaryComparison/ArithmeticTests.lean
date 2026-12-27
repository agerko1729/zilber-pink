import ZilberPink.TernaryComparison.Target
import ZilberPink.ModelConjugation.AbsoluteDegree
import ZilberPink.SpinSweepProduct

/-!
# Degree estimates equivalent to the ternary conjecture

Only arithmetic principal opens and full rational ternary systems
of weight zero occur. One test uses an algebraic input. The
other adds one algebraic frozen fiber and uses just the whole
principal open as input. Both allow constants depending on the
system and input. The estimates themselves remain conjectural.
-/

namespace ZilberPink.Coordinates

open Set SpinProduct AffinePrincipal WeightedVariation ModelConjugation RationalAdvance
noncomputable section

namespace RankOneProducts

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r}

theorem frozen_ternary_arithmetic (hv : FullTernary (A := A) V) (ha : A.M.StableOverAlgebraics)
    {c : A.X} (hc : A.M.AlgebraicPoint c) :
    HasTernaryIdeals (B := A) (V.frozenPair c) ∧ (V.frozenPair c).ArithmeticSpecials (B := A) := by
  let hk := A.M.regular_id.segreMk (A.M.regular_const A.M c)
  have hb := A.M.stableOverAlgebraics_segre A.M ha ha
  have hu := hv.external hv rfl
  obtain ⟨z, D, hD, _⟩ := hu
  have ht : HasTernaryIdeals (B := A.product A) (V.productSum V rfl) := ⟨z, D, hD⟩
  refine ⟨ht.pullback (B := A) hk, ((hv.external hv rfl).arithmetic hb).pullback hk ha hb ?_⟩
  intro σ x
  change (⟨ha.act σ x, c⟩ : (A.product A).X) = hb.act σ ⟨x, c⟩
  rw [A.M.act_segre A.M ha ha σ ⟨x, c⟩]
  exact ProjectiveModel.Product.ext rfl (ha.act_of_algebraicPoint σ hc).symm

/-- The only other mark is a single algebraic point of the same system. -/
def FrozenTernaryDegreeTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    let A := obj p hp
    ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
      ∀ c : A.X, A.M.AlgebraicPoint c →
        let W := V.frozenPair c
        AbsolutePolynomialBound A (optima W.data.e (inside (whole A.X : Set A.X))) (lieDenominator W)

def FrozenTernaryHeightTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    let A := obj p hp
    ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
      ∀ c : A.X, A.M.AlgebraicPoint c →
        let W := V.frozenPair c
        AbsolutePolynomialBound A (optima W.data.e (inside (whole A.X : Set A.X))) W.intrinsicHeight

theorem FrozenTernaryDegreeTest.frozen (h : FrozenTernaryDegreeTest) : FrozenTernaryTest := by
  intro d p hp ha r V hw hv c hc
  let A := obj p hp
  let hb := stable p ha hp
  obtain ⟨ht, hs⟩ := frozen_ternary_arithmetic hv hb hc
  have hi := invariant_ternary ht
  have hf := (hi.arithmetic_input_iff_degree hb hs (whole A.X) A.M.definedOverAlgebraics_univ).mpr
    (h d p hp ha r V hw hv c hc)
  exact (Variation.boundsDrops_of_finite hf).arithmeticPoints

theorem FrozenTernaryTest.height (h : FrozenTernaryTest) : FrozenTernaryHeightTest := by
  intro d p hp ha A r V _ hv c hc
  let hb := stable p ha hp
  have ht := (frozen_ternary_arithmetic hv hb hc).1
  exact AbsolutePolynomialBound.of_finite (h.finiteOptima hb ht _ (whole A.X).isClosed)

theorem FrozenTernaryHeightTest.degree (h : FrozenTernaryHeightTest) : FrozenTernaryDegreeTest :=
  fun d p hp ha r V hw hv c hc => (h d p hp ha r V hw hv c hc).denominator

/-- Without freezing, allow arbitrary irreducible arithmetic inputs. -/
def ArithmeticTernaryDegreeTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    let A := obj p hp
    ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
      ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
        AbsolutePolynomialBound A (optima V.data.e (inside (Y : Set A.X))) (lieDenominator V)

def ArithmeticTernaryHeightTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    let A := obj p hp
    ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
      ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
        AbsolutePolynomialBound A (optima V.data.e (inside (Y : Set A.X))) V.intrinsicHeight

theorem ArithmeticTernaryDegreeTest.principal (h : ArithmeticTernaryDegreeTest)
    {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    {r : ℕ} {W : Variation (obj p hp).M r} (hw : W.weight = 0) (hv : FullTernary (A := obj p hp) W) :
    W.FiniteOptima := by
  let hb := stable p ha hp
  have hs := hv.arithmetic hb
  obtain ⟨z, D, hD, hl⟩ := hv
  have ht : HasTernaryIdeals (B := obj p hp) W := ⟨z, D, hD⟩
  exact ((invariant_ternary ht).finiteOptima_iff_absolute hb hs).mpr (h d p hp ha r W hw ⟨z, D, hD, hl⟩)

theorem ArithmeticTernaryDegreeTest.frozen (h : ArithmeticTernaryDegreeTest) : FrozenTernaryTest := by
  intro d p hp ha r V hw hv c _
  let A := obj p hp
  let C := A.product A
  let T : WeightedVariation C.M 0 := ⟨_, V.productSum V rfl, hw⟩
  let H := productIso p p hp hp
  have hr : FullTernary (A := C) T.V := hv.external hv rfl
  have he := h.principal (SpinSweep.algebraic_product ha ha) (W := T.V.pullback H.inverse) T.weight (hr.pull_iso H)
  have hs := he.regular_pullback H.regular (obj _ (productPolynomial_ne_zero p p hp hp)).smooth
  change (pullback H.regular (pullback H.inverse T)).V.FiniteOptima at hs
  rw [pullback_eq_of_comp H.regular H.inverse C.M.regular_id T
    (funext fun x => H.map.symm_apply_apply x)] at hs
  have hf : (V.frozenPair c).FiniteOptima :=
    hs.regular_pullback (A.M.regular_id.segreMk (A.M.regular_const A.M c)) C.smooth
  exact (Variation.boundsDrops_of_finite (hf _ (whole A.X).isClosed)).arithmeticPoints

theorem FrozenTernaryTest.arithmeticHeight (h : FrozenTernaryTest) : ArithmeticTernaryHeightTest := by
  rintro d p hp ha A r V _ ⟨z, D, hD, _⟩ Y _
  have hf := h.finiteOptima (A := A) (stable p ha hp) (V := V) ⟨z, D, hD⟩
  exact AbsolutePolynomialBound.of_finite (hf _ Y.isClosed)

theorem ArithmeticTernaryHeightTest.degree (h : ArithmeticTernaryHeightTest) : ArithmeticTernaryDegreeTest :=
  fun d p hp ha r V hw hv Y hY => (h d p hp ha r V hw hv Y hY).denominator

end RankOneProducts

namespace BKU
open RankOneProducts

theorem ternaryConjecture_iff_frozen_degree : TernaryConjecture ↔ FrozenTernaryDegreeTest :=
  ternaryConjecture_iff_frozenTernaryTest.trans ⟨fun h => h.height.degree, fun h => h.frozen⟩

theorem ternaryConjecture_iff_frozen_height : TernaryConjecture ↔ FrozenTernaryHeightTest :=
  ternaryConjecture_iff_frozenTernaryTest.trans ⟨fun h => h.height, fun h => h.degree.frozen⟩

theorem ternaryConjecture_iff_arithmetic_degree : TernaryConjecture ↔ ArithmeticTernaryDegreeTest :=
  ternaryConjecture_iff_frozenTernaryTest.trans ⟨fun h => h.arithmeticHeight.degree, fun h => h.frozen⟩

theorem ternaryConjecture_iff_arithmetic_height : TernaryConjecture ↔ ArithmeticTernaryHeightTest :=
  ternaryConjecture_iff_frozenTernaryTest.trans ⟨fun h => h.arithmeticHeight, fun h => h.degree.frozen⟩

end BKU
end
end ZilberPink.Coordinates
