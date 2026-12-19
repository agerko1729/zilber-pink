import ZilberPink.AlgebraicLocalEquivalence
import ZilberPink.EmbeddingChart
import ZilberPink.QuotientModelGerm

/-!
# Algebraic regularity tests for period quotient germs

The comparison requires an algebraic model of the germ with its
relative holomorphic functions. It is applicable to subsets
including image closures, also at points with stabilizers.
-/

namespace ZilberPink.Coordinates
open ComplexGerms Set
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {Y : Subvariety X} {x : X} {j : Fin n}
    {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)}

namespace DomainQuotient

theorem EmbeddingChart.regular_iff_regularLocalRing {D : Set (polarizedFrames w a Q)}
    {A : Set (DomainQuotient Γ D)} {u y : DomainQuotient Γ D} {d : ℕ} (L : EmbeddingChart u d)
    (hy : y ∈ L.region) (hyA : y ∈ A) (hx : x ∈ (Y : Set X)) (hj : M.rep x j ≠ 0)
    (h : BiholomorphicAt (M.affinePiece j Y) (M.chart j x) (L.coord '' (A ∩ L.region)) (L.coord y))
    (k : ℕ) :
    Regular A y k ↔ IsRegularLocalRing (M.localRing Y hx hj) ∧ k = (Order.height Y).toNat :=
  (L.regular_iff hy hyA k).trans ((h.regularAt_iff k).symm.trans (M.regularAt_iff_regularLocalRing Y hx hj))

end DomainQuotient

namespace PolarizedQuotient

theorem ModelGerm.regular_iff_regularLocalRing {A : Set (PolarizedQuotient w a Q Γ)}
    {y : PolarizedQuotient w a Q Γ} (h : ModelGerm A y (M.affinePiece j Y) (M.chart j x))
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hx : x ∈ (Y : Set X)) (hj : M.rep x j ≠ 0) (k : ℕ) :
    RegularQuotient A y k ↔ IsRegularLocalRing (M.localRing Y hx hj) ∧ k = (Order.height Y).toNat :=
  (h.regular_iff hQ k).trans (M.regularAt_iff_regularLocalRing Y hx hj)

end PolarizedQuotient
end ZilberPink.Coordinates
