import ZilberPink.GOCompactExtension
import ZilberPink.MONormal

/-!
# Algebraic monodromy of an open restriction

Both the generic group and the full monodromy subgroup
are unchanged. Normalization on the compact extension
therefore gives normalization on the open base.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (he : V.HasCompactExtension)

include hs he

theorem normalMonodromy_of_extension (z : X) : V.NormalMonodromy z := by
  obtain ⟨T, _, _, m, N, W, f, hf, ht, hk, ho, hi, rfl⟩ := he
  unfold NormalMonodromy algebraicMonodromy
  rw [W.pullback_monodromyGroup_eq hf ht ho hi z,
    W.pullback_genericGroup hf ht hs (hf.denseRange_of_points (hf.denseRange_onPoints ho)) z]
  exact W.normalMonodromy_compact ht (f z) hk

end ZilberPink.Coordinates.Variation
