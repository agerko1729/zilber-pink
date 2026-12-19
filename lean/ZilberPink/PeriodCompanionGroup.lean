import ZilberPink.PeriodCompanion

/-!
# The proper parametrization controls transported loci in the original marking
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

theorem HasPeriodCompanion.transported (hΓ : V.monodromyGroup z ≤ Γ)
    (h : V.HasPeriodCompanion hΓ) (hs : M.Smooth) (hl : V.DomainLevel hs z Γ)
    (hQ : Γ ≤ PeriodSymmetry.isometries (V.Q z)) (hI : ∀ e ∈ Γ, e.integral) :
    V.ClosedTransported := by
  letI := V.t2Space_domain hs hΓ hl
  obtain ⟨B,L,f,hf,g,hg,q,hd,hq,he,_,W,hW,hw⟩ := h
  obtain ⟨R,hR,hu,hc⟩ := hf.exists_full_match hg (V.continuous_hodgePeriodMap hΓ hs) hq
    (fun u => Subtype.ext (he u)) hd
  refine V.closedTransported_of_relation W hs hR hu hW fun u ht => ?_
  have hh := hw u.fst
  rw [hc _ ht] at hh
  change GroupWitness _ _ (PolarizedQuotient.forget Γ (V.polarizedPeriodMap hΓ (M.point u.snd))) _ _ at hh
  rw [V.forget_polarizedPeriodMap] at hh
  exact (V.groupWitness hΓ _).agreement hh hQ hI

end
end ZilberPink.Coordinates.Variation
