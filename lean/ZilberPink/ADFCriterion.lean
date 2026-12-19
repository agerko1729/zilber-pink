import ZilberPink.ADFFiniteness
import ZilberPink.ACPOptima

/-!
# Reduction to a single numerical curve test

In period rank one the conclusion for the chosen rational
domain is equivalent to finiteness of the optima of a
curve pullback on its whole base, using a curve whose map
induces a surjection on fundamental groups. The same
criterion is equivalent to finiteness for all closed
inputs of the original variation.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ) (hp : V.data.p (whole X) = 1)

include hs hl hp

theorem finite_union_iff_curve_optima_one (A : M.SurjectiveCurve) :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) ↔
      (optima (V.pullback A.regular).data.e univ).Finite :=
  V.finite_union_iff_optima_of_closed_singular_one hs hΓ hl hp A
    (V.isClosed_hodgeSingular_preimage_one hs hΓ hl hp.le)

theorem finite_union_iff_finiteOptima_one :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) ↔ V.FiniteOptima := by
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  exact (V.finite_union_iff_curve_optima_one hs hΓ hl hp A).trans
    (V.finiteOptima_iff_curve_one hs hp hΓ hl A).symm

theorem chosenConclusion_iff_finiteOptima_one :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔ V.FiniteOptima :=
  (V.finite_union_iff_conclusion_one hs hΓ hp (V.singular_proper_of_period_le_one hs hΓ hl hp.le)).symm.trans
    (V.finite_union_iff_finiteOptima_one hs hΓ hl hp)

theorem finite_union_iff_exceptional_periods_one :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) ↔
      (V.chosenPeriodMap hΓ '' V.exceptionalPoints).Finite := by
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  exact (V.finite_union_iff_curve_optima_one hs hΓ hl hp A).trans
    (V.finite_exceptional_periods_iff_curve hs hΓ hl hp A).symm

end ZilberPink.Coordinates.Variation
