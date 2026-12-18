import ZilberPink.LowRank
import ZilberPink.SmoothImage

/-!
# Numerical atypicality on smooth bases

In arbitrary base dimension an orbit dimension of at most one
rules out numerical exceptions. For finite inputs and for the
whole base this gives both locus conclusions. At zero period
dimension both conclusions hold for arbitrary inputs.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

theorem imageNumerical_empty_of_full (hs : M.Smooth)
    (ha : V.data.a (whole X) ≤ V.data.p (whole X)) (z : X) : V.imageNumerical z = ∅ := by
  rw [V.imageNumerical_eq_smooth hs, numerical_empty_of_full V ha]

theorem imageNumerical_empty_of_domain_le_one (hs : M.Smooth)
    (ha : V.data.a (whole X) ≤ 1) (z : X) : V.imageNumerical z = ∅ := by
  rw [V.imageNumerical_eq_smooth hs]
  exact numerical_empty_of_domain_le_one V ha (Or.inr (hs.2.analyticCover M.classicallyConnected))

theorem imageNumerical_empty_low_rank (hs : M.Smooth) (hr : r ≤ 3) (z : X) :
    V.imageNumerical z = ∅ :=
  V.imageNumerical_empty_of_domain_le_one hs (V.domain_le_one_low_rank hr _) z

/-- At zero period dimension, closedness of the input is unnecessary. -/
theorem imageConclusion_of_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0)
    (z : X) (A : Set X) : V.ImageLocusConclusion z A :=
  (V.imageLocusConclusion_iff_smooth hs z A).mpr
    (conclusion_period_zero V hs (hs.2.analyticCover M.classicallyConnected) hp A)

theorem imageConclusion_of_numerical_empty (hs : M.Smooth) {z : X} (hn : V.imageNumerical z = ∅)
    {A : Set X} (hA : A.Finite ∨ A = univ) : V.ImageLocusConclusion z A := by
  rw [V.imageNumerical_eq_smooth hs] at hn
  apply (V.imageLocusConclusion_iff_smooth hs z A).mpr
  constructor
  · apply finiteLocus_of_finite_max hs.1
    rw [hn]
    exact finite_empty.subset fun _ h => h.1
  · rcases hA with hA | rfl
    · apply finiteLocus_of_finite_max hs.1
      have hf : (inside A).Finite := by
        apply Set.Finite.preimage _ hA.powerset
        exact fun _ _ _ _ he => SetLike.coe_injective he
      apply hf.subset
      rintro Z ⟨hz | hz, _⟩
      · rw [hn] at hz
        exact hz.elim
      · exact hz.2
    · apply finiteLocus_of_whole_mem hs.1
      exact Or.inr ⟨fun Y h => (not_lt_of_ge (le_whole Y) h).elim, subset_univ _⟩

theorem imageConclusion_low_rank_finite (hs : M.Smooth) (hr : r ≤ 3) (z : X)
    {A : Set X} (hA : A.Finite) : V.ImageLocusConclusion z A :=
  V.imageConclusion_of_numerical_empty hs (V.imageNumerical_empty_low_rank hs hr z) (Or.inl hA)

theorem imageConclusion_low_rank_univ (hs : M.Smooth) (hr : r ≤ 3) (z : X) :
    V.ImageLocusConclusion z univ :=
  V.imageConclusion_of_numerical_empty hs (V.imageNumerical_empty_low_rank hs hr z) (Or.inr rfl)

end ZilberPink.Coordinates.Variation
