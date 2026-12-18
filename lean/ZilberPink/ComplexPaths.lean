import Mathlib.Topology.Connected.LocPathConnected
import ZilberPink.ComplexTopology

/-!
# Paths in the space of complex points

Smoothness gives a basis of path-connected neighborhoods.
An analytic cover of a nonempty subset gives paths within
that subset, without a smoothness assumption.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}

namespace ProjectiveModel

/-- Small parameter balls have path-connected images containing
a classical neighborhood of the center. -/
theorem SmoothOfDim.locPathConnected_points (hs : M.SmoothOfDim d) :
    LocPathConnectedSpace M.Points := by
  constructor
  intro z
  rw [hasBasis_self]
  intro U hU
  obtain ⟨L⟩ := hs.exists_local_plot (M.value z)
  let f := M.point ∘ L.g
  have h₀ : f 0 = z := by simp [f, L.center]
  have ht : Tendsto f (𝓝 0) (𝓝 z) := h₀ ▸ L.plot.continuousAt_point.tendsto
  obtain ⟨δ, hd, hb⟩ := Metric.mem_nhds_iff.mp (L.plot.eventually_plot.and (ht.eventually hU))
  let B := Metric.ball (0 : Vec d) δ
  have hc : ContinuousOn f B := continuousOn_point_of_plots fun t h => (hb h).1
  have hn : M.Near (M.value z) (fun x => M.point x ∈ f '' B) := by
    apply L.near_of_eventually
    filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hd] with t h
    exact ⟨t, h, rfl⟩
  exact ⟨f '' B, (M.eventually_point_iff (M.value z) (· ∈ f '' B)).mpr hn,
    (Metric.isPathConnected_ball hd).image' hc, image_subset_iff.mpr fun t h => (hb h).2⟩

theorem SmoothOfDim.pathConnected_points (hs : M.SmoothOfDim d) [Nonempty X]
    (hc : M.ClassicallyConnected) : PathConnectedSpace M.Points := by
  haveI := hs.locPathConnected_points
  haveI := M.connectedSpace_points_iff.mpr ⟨inferInstance, hc⟩
  exact PathConnectedSpace.of_locPathConnectedSpace

end ProjectiveModel

/-- Join the images of paths in the parameter domains at points
of overlap. This also works when the dimensions of the plots vary. -/
theorem AnalyticCover.isPathConnected_points {Y : Set X}
    (hc : AnalyticCover M Y) (hy : Y.Nonempty) : IsPathConnected (M.value ⁻¹' Y) := by
  obtain ⟨C, hC⟩ := hc
  let A (i : C.index) := (M.point ∘ (C.chart i).f) '' (C.chart i).U
  have hp (i) : IsPathConnected (A i) :=
    ((hC i).1.isConnected_iff_isPathConnected.mp (hC i).2.1).image'
      (ProjectiveModel.continuousOn_point_of_plots (hC i).2.2)
  have hs (i) : A i ⊆ M.value ⁻¹' Y := by
    rintro _ ⟨u, hu, rfl⟩
    exact C.lands i hu
  have path (i j : C.index) : ∀ x ∈ A i, ∀ y ∈ A j, JoinedIn (M.value ⁻¹' Y) x y := by
    have h := C.connected i j
    induction h with
    | refl => exact fun x hx y hy => ((hp i).joinedIn x hx y hy).mono (hs i)
    | @tail j k _ e ih =>
      obtain ⟨O, _, ⟨u, hu⟩, he⟩ := e
      obtain ⟨v, hv, hv'⟩ := he u hu
      let z := M.point ((C.chart j).f u)
      have hj : z ∈ A j := ⟨u, u.property, rfl⟩
      have hk : z ∈ A k := ⟨v, hv, congrArg M.point hv'⟩
      exact fun x hx y hy => (ih x hx z hj).trans (((hp k).joinedIn z hk y hy).mono (hs k))
  obtain ⟨x, hx⟩ := hy
  refine ⟨M.point x, hx, ?_⟩
  intro z hz
  obtain ⟨i, u, hu, hu'⟩ := C.covers hx
  obtain ⟨j, v, hv, hv'⟩ := C.covers (show M.value z ∈ Y from hz)
  exact path i j _ ⟨u, hu, congrArg M.point hu'⟩ _ ⟨v, hv, congrArg M.point hv'⟩

end ZilberPink.Coordinates
