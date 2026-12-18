import ZilberPink.CoveredRanks
import ZilberPink.FiberRankBound
import ZilberPink.FlagCoordinates
import ZilberPink.GenericIsolation
import ZilberPink.SpecialSheet

/-!
# Both local inequalities of §9 without analytic local rings

At a regular, isolated center of maximal period rank in Z,
the sheet coming from the larger variety Y controls the orbit
equations. A flat marking gives analytic coordinates for the
period fibers. The isolated fiber argument applies to both maps.
-/

namespace ZilberPink.Coordinates.Variation

open Set Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {Z Y : Subvariety X} {i x : X}

theorem inequalities_at_isolated (hs : M.Smooth) (hc : AnalyticCover M (Y : Set X))
    (hle : Z ≤ Y) (hx : V.Isolated Z i x) (hj : V.JointRanksAt Z x) :
    sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z ∧ sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z := by
  obtain ⟨A, k, F, hf, hk, hi⟩ := V.exists_isolating_sheet hs hc hle hx
  obtain ⟨B⟩ := hj.2.2.1
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  refine ⟨?_, (A.codim_bound P B.toLocalPlot hf hi).trans_eq hk⟩
  obtain ⟨l, H, hH, hlocal⟩ := V.exists_flag_coordinates hs hx.2.1
  obtain ⟨D, hD, hxD, hsub⟩ := hx.2.2.2.2
  have hZ : M.Near x (fun y => M.point y ∈ closure A.S → H y = H x → y ∈ (Z : Set X)) :=
    (hlocal.and (M.near_of_isOpen hD.isOpen_compl hxD)).mono fun _ hy _ he =>
      (hsub (V.fiber_le_orbit hx.2.1 (hy.1.1 he))).resolve_right hy.2
  have hU : M.Near x (fun y => ∀ C : M.ImmersedPlot Y y (Order.height Y).toNat,
      (finrank ℂ (fderiv ℂ (H ∘ C.g) 0).toLinearMap.range : ℤ) ≤ V.data.p Y) := by
    refine (hlocal.and (V.openPatch i x hx.2.1)).mono fun y hy C => ?_
    obtain ⟨S, hS⟩ := V.transversality i _ C.g C.plot
      (C.plot.eventually_of_near (V.openPatch i _ (C.center.symm ▸ hy.2)))
    rw [hy.1.2 _ _ _ C.center C.plot hS]
    exact V.flagRank_le_period C.plot C.lands (C.center.symm ▸ hy.2) hS
  have hr := A.fiber_rank_bound P B.toLocalPlot hH hZ hU
  obtain ⟨S, hS⟩ := V.transversality i _ B.g B.plot
    (B.plot.eventually_of_near (V.openPatch i _ (B.center.symm ▸ hx.2.1)))
  rwa [hlocal.self.2 _ _ _ B.center B.plot hS, hj.2.2.2 _ B.toLocalPlot i hx.2.1 S hS] at hr

/-- The two covers and closedness of transported tensor loci suffice.
No lift of the inclusion of Z into Y is required. -/
theorem inequalities_of_covers (hs : M.Smooth) (ht : V.ClosedTransported)
    (hcZ : AnalyticCover M (Z : Set X)) (hcY : AnalyticCover M (Y : Set X))
    (hz : Z ∈ V.data.special) (hle : Z ≤ Y) :
    sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z ∧ sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z := by
  obtain ⟨A, hA, hn, hi⟩ := V.exists_closed_exceptional_isolated hz ht hcZ
  obtain ⟨x, hx, hxA, hj⟩ := V.exists_joint_ranks_of_cover hs hcZ hA hn
  exact V.inequalities_at_isolated hs hcY hle (hi x hx hxA hj.1 x (V.covers x)) hj

theorem geometry_of_covers_and_closed (hs : M.Smooth)
    (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (ht : V.ClosedTransported) : Geometry V :=
  V.geometry_of_covers hc
    (fun Z Y hz hle => (V.inequalities_of_covers hs ht (hc Z) (hc Y) hz hle).1)
    (fun Z Y hz hle => (V.inequalities_of_covers hs ht (hc Z) (hc Y) hz hle).2)

/-- Alternative using a smooth model dominating the smaller subvariety. -/
theorem inequalities_of_model (hs : M.Smooth) (ht : V.ClosedTransported)
    (D : DominatingModel M (Z : Set X)) (hc : AnalyticCover M (Y : Set X))
    (hz : Z ∈ V.data.special) (hle : Z ≤ Y) :
    sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z ∧ sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z :=
  V.inequalities_of_covers hs ht D.analyticCover hc hz hle

theorem geometry_of_domination (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, Nonempty (DominatingModel M (Y : Set X)))
    (ht : V.ClosedTransported) : Geometry V :=
  V.geometry_of_covers_and_closed hs (fun Y => (Classical.choice (hd Y)).analyticCover) ht

end ZilberPink.Coordinates.Variation
