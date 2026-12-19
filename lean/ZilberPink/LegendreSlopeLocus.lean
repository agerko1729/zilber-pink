import ZilberPink.LegendreSlopeRanks
import ZilberPink.ACLCombined
import ZilberPink.PeriodGeometry

/-!
# One numerical exception and the full finite-union statement for very general slopes
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace Dilation

open AffineLine
variable {c : ℂ}

variable (h : c ∉ bad)

theorem exceptional_eq : (system (nonzero h)).exceptionalPoints = {center (nonzero h)} := by
  ext x
  have hn : 0 ≤ (system (nonzero h)).pointOrbitRank x := Filtered.rank_nonneg _ _
  simp only [Variation.exceptionalPoints,mem_setOf_eq,domain h,mem_singleton_iff,← rank_zero h x]
  omega

theorem numerical : locus (system (nonzero h)).data.numerical = {center (nonzero h)} :=
  ((system (nonzero h)).locus_numerical_curve (sdim_whole _).le
    (analyticCover _ (whole _))).trans (exceptional_eq h)

variable {z : Space (poles c)} {Γ : Subgroup (RationalChange 4)}
  (hΓ : (system (nonzero h)).monodromyGroup z ≤ Γ)
  (hl : (system (nonzero h)).DomainLevel (smooth _) z Γ)

include hl

theorem locus_eq : locus ((system (nonzero h)).atypicalByDimension hΓ) =
    {center (nonzero h)} ∪ ((system (nonzero h)).groupDrop ∩
      ((system (nonzero h)).chosenPeriodMap hΓ ⁻¹' (system (nonzero h)).hodgeSingular hΓ)) := by
  let V := system (nonzero h)
  rw [V.atypicalByDimension_eq (smooth _) hΓ hl,
    V.locus_combined_one (smooth _) hΓ (period _) (V.domainGeometry (smooth _) hΓ hl).2.2,
    Variation.combinedPoints,exceptional_eq h]

/-- Every slope outside one countable set satisfies the full conclusion
at all domain levels. The singular part can depend on the level. -/
theorem zilberPink : FiniteUnion ((system (nonzero h)).atypicalByDimension hΓ) := by
  let V := system (nonzero h)
  obtain ⟨_,hc,hn⟩ := V.domainGeometry (smooth _) hΓ hl
  have hfin : V.exceptionalPoints.Finite := by
    rw [exceptional_eq h]
    exact finite_singleton _
  have hi := (V.imageConclusion_curve_iff (sdim_whole _).le (analyticCover _ (whole _)) z hc).mpr hfin
  rw [V.atypicalByDimension_eq (smooth _) hΓ hl]
  exact ((V.chosenConclusion_iff hΓ (smooth _)).mpr ⟨hi,hn⟩).2.1.finiteUnion

end Dilation
end
end ZilberPink.Legendre
