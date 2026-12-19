import ZilberPink.MTDirectProjection
import ZilberPink.MTVariationQuotient

/-! # Local Hodge quotients from a direct sum -/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (he : V.weight = W.weight)

theorem directSum_quotient_left : (V.directSum W he).LocalHodgeQuotient V := by
  let U := V.directSum W he
  refine ⟨rfl, fun x => ⟨x, x, HodgeSum.projLeft r s, ?_⟩⟩
  exact (U.openPatch x x (U.covers x)).mono fun y hy => ⟨hy, hy.1, V.directSum_compatible_left W he hy⟩

theorem directSum_quotient_right : (V.directSum W he).LocalHodgeQuotient W := by
  let U := V.directSum W he
  refine ⟨he, fun x => ⟨x, x, HodgeSum.projRight r s, ?_⟩⟩
  exact (U.openPatch x x (U.covers x)).mono fun y hy => ⟨hy, hy.2, V.directSum_compatible_right W he hy⟩

end ZilberPink.Coordinates.Variation
