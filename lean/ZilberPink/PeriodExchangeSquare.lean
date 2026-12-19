import ZilberPink.PeriodProductCover
import ZilberPink.PeriodExchangeEqual

/-!
# Equal periods form an algebraic relation at the chosen level
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)}

theorem Variation.isClosed_equalPeriod (hs : M.Smooth) (hc : M.HasExactCrossingCover)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) :
    IsClosed {t : M.Product M | V.chosenPeriodMap hΓ t.fst = V.chosenPeriodMap hΓ t.snd} :=
  PeriodSymmetry.isClosed_equal (M.regular_fst M) (M.regular_snd M)
    (M.smooth_segre M hs hs) (hc.segre hc) V hs hΓ hl

end
end ZilberPink.Coordinates
