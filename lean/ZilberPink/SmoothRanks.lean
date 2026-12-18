import ZilberPink.CoveredRanks
import ZilberPink.RegularMaxima

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {Y : Subvariety X} {E : Set X}

/-- On a smooth base, the group dimension, orbit dimension and period
rank attain their maxima simultaneously at a regular point of the
subvariety outside any prescribed proper closed condition. -/
theorem exists_joint_ranks (hs : M.Smooth) (he : IsClosed E) (hn : ¬ (Y : Set X) ⊆ E) :
    ∃ x ∈ (Y : Set X), x ∉ E ∧ V.JointRanksAt Y x :=
  V.exists_joint_ranks_of_maxima_near hs (fun _ hx _ hp => V.exists_maxima_near hs hx hp) he hn

end ZilberPink.Coordinates.Variation
