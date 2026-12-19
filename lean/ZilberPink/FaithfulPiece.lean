import ZilberPink.FaithfulSpread
import ZilberPink.PunctureTowerInjective

/-!
# A split exact spread after removing a proper closed subset

Choose the relative discriminants before taking a new
spread. The marked fiber meets their complement, and
these auxiliary coordinates detect loops of that open
inside the new total space.
-/

namespace ZilberPink.Coordinates

theorem ModelObj.exists_faithful_piece (A : ModelObj) :
    ∃ P : SmoothPiece A (whole A.X), ∀ z : P.B.X, Nonempty (FaithfulSpread P.B z) := by
  obtain ⟨D⟩ := Spread.exists_data A (Classical.arbitrary A.X)
  obtain ⟨F⟩ := D.exists_chart
  obtain ⟨p,hp,ha,hcov⟩ := F.L.obj.exists_coordinate_cover F.k F.q F.L.stable F.sectionAt
  obtain ⟨q,hq,hqa,hsub,hi⟩ := PathCover.exists_relative_injective p hp ha
  let R : F.Test := ⟨q,hq,hqa⟩
  have hc : IsCoveringMap R.projection := (hcov R.plane R.isOpen_plane (fun t ht => hsub t ht)).1
  exact ⟨R.piece,R.exists_faithful hc (hi _)⟩

end ZilberPink.Coordinates
