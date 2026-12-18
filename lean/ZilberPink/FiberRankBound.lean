import ZilberPink.IsolatedRank
import ZilberPink.IsolatingCoordinates

/-!
# Fiber dimension inequality for an isolated condition on a regular sheet

On the smaller subvariety add just enough coordinates to isolate
the given fiber. Perturb its squared norm on the sheet. Comparing
ranks near the extremum bounds the dimension of the ambient variety.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n k d : ℕ} {M : ProjectiveModel X n}
    {Y Z : Subvariety X} {x : X} {F : X → Vec k}

/-- A signed dimension estimate. A bound on the nearby ranks on
full-dimensional immersed plots of Y suffices. -/
theorem RegularSheet.fiber_rank_bound (A : M.RegularSheet Y x) (L : M.LocalPlot univ x d)
    (B : M.LocalPlot (Z : Set X) x (Order.height Z).toNat) (hf : M.GermAnalytic F x)
    (hi : M.Near x (fun y => M.point y ∈ closure A.S → F y = F x → y ∈ (Z : Set X)))
    {m : ℤ} (hm : M.Near x (fun y => ∀ P : M.ImmersedPlot Y y (Order.height Y).toNat,
      (finrank ℂ (fderiv ℂ (F ∘ P.g) 0).toLinearMap.range : ℤ) ≤ m)) :
    sdim Y - m ≤ sdim Z - (finrank ℂ (fderiv ℂ (F ∘ B.g) 0).toLinearMap.range : ℤ) := by
  obtain ⟨l, Q, he, hQ, hiso⟩ := B.exists_isolating_coordinates hf
  have hh : M.Near x (fun y => M.point y ∈ closure A.S → F y = F x → Q y = Q x → y = x) :=
    (hi.and hiso).mono fun _ hy hS hF hq => hy.2 (hy.1 hS hF) hF hq
  obtain ⟨y, P, hp, hn⟩ := A.exists_full_rank L hf hQ hh hm
  have h := hp P
  unfold sdim
  omega

/-- A system of k holomorphic equations cutting the sheet down
to the smaller subvariety bounds its codimension by k. -/
theorem RegularSheet.codim_bound (A : M.RegularSheet Y x) (L : M.LocalPlot univ x d)
    (B : M.LocalPlot (Z : Set X) x (Order.height Z).toNat) (hf : M.GermAnalytic F x)
    (hi : M.Near x (fun y => M.point y ∈ closure A.S → F y = F x → y ∈ (Z : Set X))) :
    sdim Y - sdim Z ≤ k := by
  have h (y : X) (P : M.ImmersedPlot Y y (Order.height Y).toNat) :
      (finrank ℂ (fderiv ℂ (F ∘ P.g) 0).toLinearMap.range : ℤ) ≤ k := by
    have hb := (fderiv ℂ (F ∘ P.g) 0).toLinearMap.range.finrank_le
    simpa only [Vec, finrank_pi, Fintype.card_fin] using (Int.ofNat_le.mpr hb)
  have he := A.fiber_rank_bound L B hf hi (M.near_of_forall x h)
  omega

end ZilberPink.Coordinates.ProjectiveModel
