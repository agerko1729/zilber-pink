import ZilberPink.PeriodSliceInduction
import ZilberPink.NumericalNonDensity
import ZilberPink.HorizontalJetConclusion

/-!
# Reduction to maximal generic period rank on the source
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Only generic rank is specified. Critical points of the period map
are allowed, and classes of period dimension zero must be counted. -/
def ImmersiveNonDensity : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    0 < V.data.p (whole B.X) → V.data.p (whole B.X) = sdim (whole B.X) →
    V.data.p (whole B.X) < V.data.a (whole B.X) →
    4 ≤ r → (∀ z, 4 ≤ V.monodromyDimension z) →
    closure (locus V.data.numerical) ≠ univ

theorem ImmersiveNonDensity.finiteOptima (h : ImmersiveNonDensity)
    (A : ModelObj) {r : ℕ} (V : Variation A.M r) : V.FiniteOptima := by
  apply V.finiteOptima_iff_nondense_slices.mpr
  intro B f hf _ hB he
  let W := V.pullback hf
  change closure (locus W.data.numerical) ≠ univ
  have hem (hh : W.data.numerical = ∅) : closure (locus W.data.numerical) ≠ univ := by
    simpa [hh,locus] using (Set.empty_ne_univ : (∅ : Set B.X) ≠ univ)
  by_cases hp : 0 < W.data.p (whole B.X)
  swap
  · obtain ⟨z⟩ := (inferInstance : Nonempty B.X)
    have hn : 0 ≤ W.data.p (whole B.X) := Int.natCast_nonneg _
    exact hem ((W.imageNumerical_eq_smooth B.smooth z).symm.trans
      (W.imageNumerical_empty_of_period_zero B.smooth (by omega) z))
  by_cases ha : W.data.p (whole B.X) < W.data.a (whole B.X)
  swap
  · exact hem (numerical_empty_of_full W (le_of_not_gt ha))
  by_cases hr : 4 ≤ r
  swap
  · exact W.numerical_nondense_of_finiteOptima (fun _ ht => W.finite_optima_low_rank (by omega) ht)
  by_cases hm : ∀ x, 4 ≤ W.monodromyDimension x
  swap
  · push Not at hm
    obtain ⟨x,hx⟩ := hm
    exact W.numerical_nondense_of_finiteOptima
      (W.finiteOptima_of_orbitSpread (W.spread_of_small_monodromy B.smooth x (by omega)))
  exact h B r W hB hp he ha hr hm

theorem zilberPink_iff_immersive_nondensity : ZilberPinkConjecture ↔ ImmersiveNonDensity := by
  rw [zilberPink_iff_numerical_nondensity]
  exact ⟨fun h B r V _ _ _ _ _ _ => h B r V,
    fun h B _ V => V.numerical_nondense_of_finiteOptima (h.finiteOptima B V)⟩
end
end ZilberPink.Coordinates
