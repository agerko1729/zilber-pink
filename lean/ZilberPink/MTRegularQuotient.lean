import ZilberPink.MTPullbackRanks
import ZilberPink.MTVariationQuotient

/-!
# Orbit projections over regular maps

A fixed rational Hodge quotient in each local marking gives strict
projection ranks for the Zariski closures of the two images. The map
of bases need not be surjective or proper.
-/

namespace ZilberPink.Coordinates.Variation.LocalHodgeQuotient

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X]
    [TopologicalSpace T] [IrreducibleSpace T] {n m r s : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {V : Variation M r} {W : Variation N s} {f : X → T} {hf : M.RegularInCharts N f}
    (h : V.LocalHodgeQuotient (W.pullback hf)) (hs : M.Smooth) (ht : N.Smooth)
    {Z Y : Subvariety X}

include h ht in
theorem orbit_le_imageClosure (Y : Subvariety X) :
    W.data.a (hf.imageClosure Y) ≤ V.data.a Y := by
  rw [← (W.pullback_ranks hf ht Y).2]
  exact h.orbit_le Y

include h hs ht in
theorem max_of_max_imageClosure {x : X} (hx : x ∈ (Y : Set X))
    (hm : V.pointOrbitRank x = V.data.a Y) :
    W.pointOrbitRank (f x) = W.data.a (hf.imageClosure Y) :=
  (h.max_of_max hs hx hm).trans (W.pullback_ranks hf ht Y).2

include h hs ht in
theorem projectionRanks_imageClosure (hle : Z ≤ Y) :
    Filtered.ProjectionRanks (V.data.a Z) (V.data.a Y)
      (W.data.a (hf.imageClosure Z)) (W.data.a (hf.imageClosure Y)) := by
  rw [← (W.pullback_ranks hf ht Z).2, ← (W.pullback_ranks hf ht Y).2]
  exact h.projectionRanks hs hle

include h hs ht in
theorem increment_imageClosure (hle : Z ≤ Y) :
    V.data.a Z - W.data.a (hf.imageClosure Z) ≤ V.data.a Y - W.data.a (hf.imageClosure Y) :=
  (h.projectionRanks_imageClosure hs ht hle).increment

variable {B : Type} [TopologicalSpace B] [IrreducibleSpace B] {d : ℕ}
    {P : ProjectiveModel B d} {U : Variation P r} {g : X → B} {hg : M.RegularInCharts P g}

/-- A comparison on a common source gives all four ranks on the two
image closures, even when neither map factors through the other. -/
theorem projectionRanks_imageClosures (hq : (U.pullback hg).LocalHodgeQuotient (W.pullback hf))
    (hs : M.Smooth) (hb : P.Smooth) (ht : N.Smooth) (hle : Z ≤ Y) :
    Filtered.ProjectionRanks (U.data.a (hg.imageClosure Z)) (U.data.a (hg.imageClosure Y))
      (W.data.a (hf.imageClosure Z)) (W.data.a (hf.imageClosure Y)) := by
  rw [← (U.pullback_ranks hg hb Z).2, ← (U.pullback_ranks hg hb Y).2]
  exact hq.projectionRanks_imageClosure hs ht hle

end ZilberPink.Coordinates.Variation.LocalHodgeQuotient
