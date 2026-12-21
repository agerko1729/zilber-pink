import ZilberPink.BKUCrossLine
import ZilberPink.BKUCrossLocus
import ZilberPink.BKUDualFinite

/-!
# Products of line variations with large moving orbit

For each dominant ordered pair, the theorem on punctured
lines only needs large moving orbit dimension on one side.
Both sides must satisfy the condition on rational ideals.
-/

namespace ZilberPink.Coordinates.LineProduct

open AffineLine Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} {a b : Axis B w} {L : List (Axis B w)} {Y : Subvariety B.X}

theorem Axis.curves_finite {x : Space a.P}
    (hi : NoProperRationalIdeal (lieSpace (a.system.V.rational_algebraicMonodromy x)))
    (hl : LargeMoving b.system.V) : (a.curves b).Finite := by
  obtain ⟨D⟩ := a.system.V.exists_monodromySplit_smooth (smooth a.P) x
  obtain ⟨_, E, hj, hd⟩ := hl
  exact a.system.V.dual_finite b.system.V (b.system.weight.trans a.system.weight.symm) D E hi hj hd

/-- Axes may repeat. Only pairs dominant on this particular
input are tested. -/
theorem finitePairs_of_dominant
    (hi : ∀ a ∈ L, ∃ x : Space a.P, NoProperRationalIdeal (lieSpace (a.system.V.rational_algebraicMonodromy x)))
    (hd : ∀ a ∈ L, ∀ b ∈ L, (a.pair_regular b).imageClosure Y = whole _ →
      LargeMoving a.system.V ∨ LargeMoving b.system.V) :
    FinitePairs L Y := by
  intro a ha b hb hy
  rcases hd a ha b hb hy with h | h
  · obtain ⟨_, hj⟩ := hi b hb
    exact Or.inr (Axis.curves_finite hj h)
  obtain ⟨_, hj⟩ := hi a ha
  exact Or.inl (Axis.curves_finite hj h)

theorem finitePairs_of_large (h : ∀ a ∈ L, LargeMoving a.system.V) (Y : Subvariety B.X) : FinitePairs L Y := by
  intro a ha b hb _
  obtain ⟨_, _, hi, _⟩ := h a ha
  exact Or.inl (Axis.curves_finite hi (h b hb))

theorem retained_finite_of_large (h : ∀ a ∈ L, LargeMoving a.system.V) (Y : Subvariety B.X) :
    {Z ∈ optima (sum (systems L)).V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite ∧
      FiniteLocus (drops L Y) ∧ PairProjector.Bound (B := B) (systems L) Y (locus (drops L Y)) := by
  have hf := finitePairs_of_large h Y
  exact ⟨hf.optima_finite, hf.finite_drops, hf.projector_bound⟩

end
end ZilberPink.Coordinates.LineProduct
