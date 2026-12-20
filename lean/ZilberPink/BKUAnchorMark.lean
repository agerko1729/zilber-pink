import ZilberPink.BKUFieldSpecials
import ZilberPink.BKUAnchorProjector
import ZilberPink.SmoothPiece

/-!
# Simultaneous genericity on a smooth open part of a subvariety
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem exists_generic_piece_mark (hb : B.M.StableOverAlgebraics) {Y : Subvariety B.X} (P : SmoothPiece B Y) :
    ∃ y : P.B.X, hb.envelope (ZilberPink.point (P.val y)) = hb.envelope Y ∧
      V.pointOrbitRank (P.val y) = V.data.a Y ∧
      (V.pullback P.regular).dimPointLie y = (V.pullback P.regular).data.g (whole P.B.X) := by
  letI := B.M.locallyCompactSpace_points
  obtain ⟨C,hc,hp,hm⟩ := V.very_general_group (V.closedTransported B.smooth) Y
  obtain ⟨x,hx,hn⟩ := B.M.exists_avoiding_countable Y
    (((B.M.arithmeticExceptional_countable (Y : Set B.X)).union hc).insert P.Uᶜ) (by
      rintro D (rfl | h | h)
      · obtain ⟨w,hw,hY⟩ := P.nonempty
        exact ⟨P.isOpen.isClosed_compl,fun ht => ht hY hw⟩
      · exact ⟨B.M.isClosed_of_described h.1,h.2⟩
      exact hp D h)
  have he := B.M.arithmeticClosure_singleton_eq hx (by
    rintro ⟨D,hD,hx⟩
    exact hn ⟨D,Or.inr (Or.inl hD),hx⟩)
  have hg : V.dimPointLie x = V.data.g Y := (hm x hx).mpr (by
    rintro ⟨D,hD,hx⟩
    exact hn ⟨D,Or.inr (Or.inr hD),hx⟩)
  have hxU : x ∈ P.U := by
    by_contra h
    exact hn ⟨_,Or.inl rfl,h⟩
  have hr : x ∈ range P.val := by rw [P.range_val];exact ⟨hxU,hx⟩
  obtain ⟨y,rfl⟩ := hr
  refine ⟨y,SetLike.coe_injective he,V.orbit_of_max_group_smooth B.smooth hx hg,?_⟩
  have hv : P.regular.imageClosure (whole P.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = _
    rw [image_univ,P.closure_range]
  rw [V.pullback_dimPointLie,(V.pullback_ranks P.regular B.smooth _).1,hv,hg]
end Variation

end
end ZilberPink.Coordinates
