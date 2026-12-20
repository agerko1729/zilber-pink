import ZilberPink.ComparisonMovingFull
import ZilberPink.ComparisonMovingConclusion

/-!
# Unconditional Hodge basis estimates at full period rank

In particular the estimates apply to arithmetic subvarieties of
strictly smaller period defect when the ambient defect is at most one.
The relative dimension criterion for optima uses source dimension.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Set Coordinates Factors
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {I : Type} [Finite I] {V : Variation M r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem bases_of_full (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hw : V.weight = 1) (U : I → UpperCharts M) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) :
    ∃ (N : ℕ → ℕ → ℕ) (k : ℕ), ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.data.p Z = V.data.a Z → V.intrinsicHeight Z ≤ (2+M.chartCost Z)^k ∧
      ∀ y ∈ (Z : Set X), V.dimPointLie y = V.data.g Z →
        V.MarkedBasisBound Q y (fun m j => (2+M.chartCost Z)^N m j) := by
  obtain ⟨N,k,hN⟩ := cost_of_frozen_matches hs hM hw U hU
  refine ⟨N,k,fun Z hZ he => ?_⟩
  simpa only [max_eq_left (Nat.zero_le _)] using hN Z hZ 0 (frozen_of_full hs hw hU he)

theorem optimalHeightBound_of_relative_dimension (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hw : V.weight = 1) (U : I → UpperCharts M) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x))
    {Y : Subvariety X} (hY : Chow.DefinedOverAlgebraics M.chow (Y : Set X)) {d : ℤ}
    (hp : ∀ Z < Y, sdim Z ≤ d + V.data.p Z) (hd : d + V.data.a Y ≤ sdim Y + 1) :
    V.OptimalHeightBound (Y : Set X) := by
  obtain ⟨_,N,hN⟩ := bases_of_full hs hM hw U hU
  apply V.optimalHeightBound_of_proper hM Y.isClosed
  refine ⟨N,fun Z hZ T hT hlt => ?_⟩
  have hzy := hlt.trans_le hT.1
  have he := hZ.2 Y ⟨Subset.rfl,hY⟩ hzy
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y at he
  have hg := hp Z hzy
  have hq := V.period_le_domain Z
  exact (hN Z hZ.1.2 (by omega)).1

variable {k : ℕ} {W : Fin k → Variation M 2} (h : ∀ i, (W i).IsElliptic)

theorem ellipticSum_full_bases (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ (Q : Matrix (Fin (ellipticSum h).r) (Fin (ellipticSum h).r) ℚ) (N : ℕ → ℕ → ℕ) (t : ℕ),
      ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
        (ellipticSum h).V.data.p Z = (ellipticSum h).V.data.a Z →
        (ellipticSum h).V.intrinsicHeight Z ≤ (2+M.chartCost Z)^t ∧ ∀ y ∈ (Z : Set X),
          (ellipticSum h).V.dimPointLie y = (ellipticSum h).V.data.g Z →
          (ellipticSum h).V.MarkedBasisBound Q y (fun m j => (2+M.chartCost Z)^N m j) := by
  obtain ⟨Q,U,hU⟩ := sum_marked_blocks h hs
  exact ⟨Q,bases_of_full hs hM (ellipticSum h).weight U hU⟩

theorem ellipticSum_numerical_height (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hd : (ellipticSum h).V.data.a (whole X) ≤ (ellipticSum h).V.data.p (whole X) + 1) :
    ∃ N : ℕ, ∀ Z ∈ (ellipticSum h).V.data.numerical, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      (ellipticSum h).V.intrinsicHeight Z ≤ (2+M.chartCost Z)^N := by
  obtain ⟨_,_,N,hN⟩ := ellipticSum_full_bases h hs hM
  refine ⟨N,fun Z hZ ha => ?_⟩
  have he := hZ.2
  change (ellipticSum h).V.data.a Z - (ellipticSum h).V.data.p Z <
    (ellipticSum h).V.data.a (whole X) - (ellipticSum h).V.data.p (whole X) at he
  have hp := (ellipticSum h).V.period_le_domain Z
  exact (hN Z ha (by omega)).1

end
end ZilberPink.Legendre.IsogenyHeight
