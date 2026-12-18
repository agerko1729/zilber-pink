import ZilberPink.BoundaryAlgebraicity
import ZilberPink.ChosenAnalytic
import ZilberPink.ComparisonLoci
import ZilberPink.ProjectiveClasses

/-!
# Finiteness after projective algebraization

On a smooth projective base the local inequalities of Section 9
and both finiteness conclusions in low rank are unconditional.
In general rank one can restrict the arithmetic hypothesis to
the finite list for the chosen input.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {A : Set X}

theorem geometry_of_projective (hs : M.Smooth) (hp : M.Projective) : Geometry V :=
  V.geometry_of_closed hs (V.closedTransported_of_projective hs.2 hp)

theorem imageConclusion_projective_of_families (hs : M.Smooth) (hp : M.Projective)
    (z : X) (hA : IsClosed A)
    (hf : ∀ Y ∈ V.comparisonLoci A, Nonempty (ComparisonFamily V (Y : Set X))) :
    V.ImageLocusConclusion z A :=
  V.imageConclusion_of_comparisonLoci hs (V.closedTransported_of_projective hs.2 hp) z hA hf

/-- On a quasi-projective model, the algebraicity question can
be localized at the missing boundary. -/
theorem imageConclusion_of_boundary_and_families (hs : M.Smooth) (P : M.ConePresentation)
    (hb : ∀ i x, x ∈ V.patch i → P.BoundaryEquations (V.transported i (V.markedGroup i x)))
    (z : X) (hA : IsClosed A)
    (hf : ∀ Y ∈ V.comparisonLoci A, Nonempty (ComparisonFamily V (Y : Set X))) :
    V.ImageLocusConclusion z A :=
  V.imageConclusion_of_comparisonLoci hs ((V.closedTransported_iff_boundary hs.2 P).mpr hb) z hA hf

/-- Pointwise orbit dimensions may be arbitrarily large provided
they differ from one another by at most one. -/
theorem imageConclusion_projective_of_spread (hs : M.Smooth) (hp : M.Projective)
    (h : V.OrbitSpreadLE univ 1) (z : X) (hA : IsClosed A) :
    V.ImageLocusConclusion z A ∧ V.imageNumerical z = ∅ :=
  ⟨V.imageConclusion_of_orbitSpread hs (V.closedTransported_of_projective hs.2 hp) h z hA,
    V.imageNumerical_eq_empty_of_orbitSpread hs (V.closedTransported_of_projective hs.2 hp) h z⟩

/-- All smooth projective bases, without a dimension bound. -/
theorem imageConclusion_projective_low_rank (hs : M.Smooth) (hp : M.Projective)
    (hr : r ≤ 3) (z : X) (hA : IsClosed A) : V.ImageLocusConclusion z A :=
  V.imageConclusion_domain_le_one hs (V.closedTransported_of_projective hs.2 hp)
    (V.domain_le_one_low_rank hr (whole X)) z hA

theorem conclusion_projective_low_rank (hs : M.Smooth) (hp : M.Projective)
    (hr : r ≤ 3) (hA : IsClosed A) : LocusConclusion V.data A :=
  V.conclusion_of_geometry_low_rank hs (V.geometry_of_projective hs hp) hr hA

variable {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  {T : Set (FlagQuotient V.label Γ)}

/-- Membership of the quotient test is locally given by holomorphic
equations on marked frames. Properness of its preimage is separate. -/
theorem chosenConclusion_projective_of_families (hs : M.Smooth) (hp : M.Projective)
    (h : V.HasFrameEquations z T) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ)
    (hf : ∀ Y ∈ V.comparisonLoci (V.chosenPeriodMap hΓ ⁻¹' T),
      Nonempty (ComparisonFamily V (Y : Set X))) : V.ChosenConclusion hΓ T :=
  (V.chosenConclusion_iff hΓ hs).mpr
    ⟨V.imageConclusion_projective_of_families hs hp z (h.isClosed_of_projective hΓ hp hs.2) hf, hn⟩

theorem chosenConclusion_projective_low_rank (hs : M.Smooth) (hp : M.Projective)
    (hr : r ≤ 3) (h : V.HasFrameEquations z T) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ) :
    V.ChosenConclusion hΓ T :=
  (V.chosenConclusion_iff hΓ hs).mpr
    ⟨V.imageConclusion_projective_low_rank hs hp hr z (h.isClosed_of_projective hΓ hp hs.2), hn⟩

end ZilberPink.Coordinates.Variation
