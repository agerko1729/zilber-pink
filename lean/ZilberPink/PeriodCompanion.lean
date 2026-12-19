import ZilberPink.PeriodGroupRelation
import ZilberPink.PeriodGraphClosed
import ZilberPink.ProperSingularGeometry

/-!
# A proper period map parametrizing all branches of the same period image
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open ProjectiveModel
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

/-- The parameter map to the original base need only be dominant. -/
def PeriodCompanion (M : ProjectiveModel X n) (D : Set (polarizedFrames w a Q))
    (p : M.Points → PolarizedQuotient w a Q Γ) (S : Set (FlagQuotient a Γ)) : Prop :=
  ∃ (B L : ModelObj) (f : L.X → X) (_ : L.M.RegularInCharts M f)
    (g : L.X → B.X) (_ : L.M.RegularInCharts B.M g) (q : B.M.Points → DomainQuotient Γ D),
      DenseRange f ∧ IsProperMap q ∧ (∀ u, (q (B.M.point (g u))).val = p (M.point (f u))) ∧
        IsClosed {y | PolarizedQuotient.forget Γ (q (B.M.point y)).val ∈ S} ∧
        ∃ W : Variation B.M r, W.ClosedTransported ∧ ∀ y,
          GroupWitness w Q (PolarizedQuotient.forget Γ (q (B.M.point y)).val) (W.Q y) (W.markedGroup y y)

variable [IrreducibleSpace X] (V : Variation M r) {z : X} (hΓ : V.monodromyGroup z ≤ Γ)

def Variation.HasPeriodCompanion := PeriodCompanion M (V.hodgeDomain z) (V.polarizedPeriodMap hΓ)
  (V.hodgeSingular hΓ)

theorem Variation.HasPeriodCompanion.closed (h : V.HasPeriodCompanion hΓ) (hs : M.Smooth)
    (hl : V.DomainLevel hs z Γ) : IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  letI := V.t2Space_domain hs hΓ hl
  obtain ⟨B,L,f,hf,g,hg,q,hd,hq,he,hb,_⟩ := h
  refine hf.isClosed_of_proper_match hg (V.continuous_hodgePeriodMap hΓ hs) hq
    (fun u => Subtype.ext (he u)) hd (V.isClosed_domainSingular_preimage_classical hs hΓ hl) hb ?_
  intro x t ht
  change PolarizedQuotient.forget Γ (q (B.M.point t)).val ∈ V.hodgeSingular hΓ ↔ _
  rw [ht]
  change PolarizedQuotient.forget Γ (V.polarizedPeriodMap hΓ (M.point x)) ∈ V.hodgeSingular hΓ ↔ _
  rw [V.forget_polarizedPeriodMap]
  rfl

end
end ZilberPink.Coordinates
