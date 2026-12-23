import ZilberPink.TernaryHeight.Legendre
import ZilberPink.TernaryHeight.Blocks
import ZilberPink.TernaryHeight.Criterion
import ZilberPink.ComparisonInversePowers

/-!
# Polynomial bounds for the denominator on arithmetic subvarieties
-/

/-!
## An arithmetic model for a moving isotropic ternary variation
-/

namespace ZilberPink.Coordinates.TernaryHeight
open Legendre Legendre.Factors Fuchsian.SpinSquare
noncomputable section
variable {A : ModelObj} {V : Variation A.M 3} {z : A.X}

theorem legendre_correspondence (ha : A.M.StableOverAlgebraics) (hw : V.weight = 0)
    (hp : 0 < V.data.p (whole A.X)) (hi : Isotropic (V.Q z)) :
    ∃ R : MatchedLocus (A := A) (B := line) V prototype,
      ∀ x : A.X, ∃ y : line.X, ⟨x, y⟩ ∈ R.locus := by
  have he := hw.trans prototype_weight.symm
  have hv := V.domain_le_one_three (whole A.X)
  have ht := prototype.domain_le_one_three (whole line.X)
  have hs := V.productSpecials_of_one (A := A) (B := line) prototype he.symm ha stable_line
    (V.arithmetic_specials_of_domain_le_one ha hv) (prototype.arithmetic_specials_of_domain_le_one stable_line ht)
    (by omega) (by have := prototype_positive; omega) hv ht
  obtain ⟨b, S, hb, hc, hd, hf, hm⟩ := bounded_relation (A := A) (B := line) V prototype he hs
    (prototype_match hw hp hi)
  exact ⟨⟨he, b, hb, S, hc, hd, hm⟩, hf⟩

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Arithmetic height comparison for pointwise ternary decompositions

The decomposition need only exist in each fiber. Neither a
globally invariant numbering of the summands nor their independence
is required.
-/

namespace ZilberPink.Coordinates.TernaryHeight
open ModelObj WeightedVariation RationalAdvance Legendre.Factors Fuchsian.SpinSquare.Dimension
noncomputable section
variable {A : ModelObj} (ha : A.M.StableOverAlgebraics) {U : WeightedVariation A.M 0}
    (hs : ∀ x, SplitFiber (A := A) U x)
include ha hs

theorem split_height : U.V.HasHeightComparison := by
  let W : WeightedVariation line.M 0 := ⟨3, prototype, prototype_weight⟩
  have he : Legendre.usual.variation.IsElliptic := ⟨rfl, Equiv.refl _, rfl⟩
  have hW : FromElliptic (B := line) W := .of_single he prototype_represents
  obtain ⟨T, ht, heq, hm⟩ := splitFiber_match (hs (Classical.arbitrary A.X))
  have H := height_of_curve_matches (A := A) (D := line) W (U.r / 3)
  change origin.joint line W (U.r / 3) = _ at heq
  rw [heq] at H
  refine H U.V U.weight ha stable_line (AffineLine.sdim_whole _).le hW (fun x => ?_)
  obtain ⟨y, e, h⟩ := hm x (hs x)
  rw [ht] at h
  exact ⟨y, e, h⟩

/-- The clearing integer at a group-maximal point is at most
a power of the arithmetic cost of the subvariety. -/
theorem split_denominator :
    ∃ N : ℕ, ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
      lieDenominator U.V Y ≤ (2 + A.M.chartCost Y)^N :=
  (heightComparison_iff U.V ha).mp (split_height ha hs)

omit hs
variable {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)
    (h : TernaryIdeals D) (hi : NullIdeals D)
include h hi

/-- The rational simple ideals may be permuted by loops. -/
theorem moving_split_denominator :
    ∃ N : ℕ, ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
      lieDenominator D.moving.variation Y ≤ (2 + A.M.chartCost Y)^N :=
  split_denominator ha (h.splitFiber hi)

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Each fixed power and simultaneous pullbacks
-/

namespace ZilberPink.Coordinates.TernaryHeight
open ModelObj WeightedVariation RationalAdvance Fuchsian.SpinSquare.Dimension
noncomputable section
variable {A : ModelObj} (ha : A.M.StableOverAlgebraics) {U : WeightedVariation A.M 0}
include ha

theorem split_height_powers (hs : ∀ x, SplitFiber (A := A) U x) : A.HeightPowers U :=
  fun k => split_height (A := origin.power A k) (origin.power_stable A origin_stable ha k)
    (SplitFiber.joint origin k hs)

variable {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)
    (h : TernaryIdeals D) (hi : NullIdeals D)
include h hi

theorem moving_split_height_powers : A.HeightPowers D.moving.weighted :=
  split_height_powers ha (h.splitFiber hi)

theorem full_split_height_powers (hf : V.FullMonodromyLie A.smooth z) :
    A.HeightPowers V.asWeighted :=
  (heightPowers_iff_moving (W := V.asWeighted) ha hf D).mpr (moving_split_height_powers ha D h hi)

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## A polynomial denominator bound for split ternary systems

The exponent is uniform in the arithmetic subvariety. The base
of the power depends on that subvariety. The theorem supplies
no absolute bound when chart costs are unbounded.
-/

namespace ZilberPink.Coordinates.TernaryHeight
open WeightedVariation AffinePrincipal RationalAdvance Fuchsian.SpinSquare.Dimension ModelObj
noncomputable section
variable {A : ModelObj} (ha : A.M.StableOverAlgebraics)
    (l : List (WeightedVariation A.M 0)) (hl : ∀ U ∈ l, Admissible U)
include hl

private theorem sum_splits (x : A.X) : SplitFiber (A := A) (sum l) x :=
  SplitFiber.sum l (fun T ht => (hl T ht).splitFiber x)

include ha

/-- Covers arbitrary finite sums, including extra rational Hodge
relations on special subvarieties. -/
theorem sum_height_powers : A.HeightPowers (sum l) :=
  split_height_powers ha (sum_splits l hl)

theorem sum_denominator :
    ∃ N : ℕ, ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
      lieDenominator (sum l).V Y ≤ (2 + A.M.chartCost Y)^N :=
  split_denominator ha (sum_splits l hl)

omit ha hl
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} (hq : PrimeChart.ArithmeticProjection.Algebraic p)
    {V : Variation (obj p hp).M r} {z : (obj p hp).X}
    (D : V.MonodromySplit (obj p hp).smooth z) (h : TernaryIdeals (A := obj p hp) D)
    (hg : D.moving.variation.UnipotentGenerators z ∨ NeatLevel (D.moving.variation.monodromyGroup z))
include hq h hg

theorem moving_height_powers : (obj p hp).HeightPowers D.moving.weighted := by
  obtain ⟨L, hL, he⟩ := exists_admissible_list D h hg
  exact (sum_height_powers (A := obj p hp) (stable p hq hp) L hL).representation (stable p hq hp) he

theorem moving_denominator :
    ∃ N : ℕ, ∀ Y : Subvariety (obj p hp).X, Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X) →
      lieDenominator (B := obj p hp) D.moving.variation Y ≤ (2 + (obj p hp).M.chartCost Y)^N := by
  let hb := stable p hq hp
  exact (heightComparison_iff (B := obj p hp) _ hb).mp
    ((ArithmeticPullbacks.id (B := obj p hp) hb D.moving.weighted).heightComparison hb (moving_height_powers hq D h hg))

theorem full_height_powers (hf : V.FullMonodromyLie (obj p hp).smooth z) :
    (obj p hp).HeightPowers V.asWeighted :=
  (heightPowers_iff_moving (W := V.asWeighted) (stable p hq hp) hf D).mpr (moving_height_powers hq D h hg)

end
end ZilberPink.Coordinates.TernaryHeight
