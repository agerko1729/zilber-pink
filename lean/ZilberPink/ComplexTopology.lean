import Mathlib.Topology.Connected.Clopen
import ZilberPink.ComplexPoints

/-!
# Topological properties of the complex points

Coordinate ratios are continuous wherever their denominators
are nonzero. The complex points are Hausdorff. Classical
connectedness and compactness agree with the corresponding
topological conditions, allowing the empty space in the
connectedness test.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

theorem isOpen_points_chart (j : Fin n) : IsOpen {z : M.Points | M.rep (M.value z) j ≠ 0} :=
  (M.isOpen_points_iff _).mpr fun _ h => ⟨j, h, univ, univ_mem, fun _ hy _ => hy⟩

theorem continuousAt_chart {j : Fin n} {x : X} (hj : M.rep x j ≠ 0) :
    ContinuousAt (M.chart j ∘ M.value) (M.point x) := by
  intro U hU
  exact (M.eventually_point_iff x (fun z => M.chart j (M.value z) ∈ U)).mpr
    ⟨j, hj, U, hU, fun _ _ hy => hy⟩

/-- If two points are limits of a common nontrivial filter,
their charts have a common nonvanishing denominator. -/
instance pointsT2 : T2Space M.Points := by
  apply t2_iff_nhds.mpr
  intro z w h
  let l := 𝓝 z ⊓ 𝓝 w
  haveI : l.NeBot := h
  let x := M.value z
  let y := M.value w
  have denom (x : X) : ∃ j, M.rep x j ≠ 0 := by
    by_contra! hn
    exact M.nonzero x (funext hn)
  obtain ⟨j, hj⟩ := denom x
  obtain ⟨k, hk⟩ := denom y
  have ht : Tendsto (M.chart j ∘ M.value) l (𝓝 (M.chart j x)) :=
    (M.continuousAt_chart hj).tendsto.mono_left inf_le_left
  have hu : Tendsto (M.chart k ∘ M.value) l (𝓝 (M.chart k y)) :=
    (M.continuousAt_chart hk).tendsto.mono_left inf_le_right
  have hj' : M.rep y j ≠ 0 := by
    have hz : ∀ᶠ t in l, M.rep (M.value t) j ≠ 0 :=
      (show l ≤ 𝓝 z from inf_le_left) ((M.isOpen_points_chart j).mem_nhds hj)
    have hw : ∀ᶠ t in l, M.rep (M.value t) k ≠ 0 :=
      (show l ≤ 𝓝 w from inf_le_right) ((M.isOpen_points_chart k).mem_nhds hk)
    have he : (fun t => M.chart j (M.value t) k * M.chart k (M.value t) j) =ᶠ[l] fun _ => 1 := by
      filter_upwards [hz, hw] with t htz htw
      simp only [chart, div_mul_div_comm, mul_comm (M.rep _ k), div_self (mul_ne_zero htz htw)]
    have hm := (tendsto_pi_nhds.mp ht k).mul (tendsto_pi_nhds.mp hu j)
    have heq : M.chart j x k * M.chart k y j = 1 :=
      tendsto_nhds_unique (hm.congr' he) tendsto_const_nhds
    intro h₀
    simp [chart, h₀] at heq
  have hv : Tendsto (M.chart j ∘ M.value) l (𝓝 (M.chart j y)) :=
    (M.continuousAt_chart hj').tendsto.mono_left inf_le_right
  exact congrArg M.point (eq_of_chart_eq hj hj' (tendsto_nhds_unique ht hv))

/-- The neighborhood condition for a classical separation is
equivalent to being clopen in the topology of complex points. -/
theorem isClopen_points_iff (A : Set M.Points) :
    IsClopen A ↔ ∀ x, M.Near x (fun y => M.point y ∈ A ↔ M.point x ∈ A) := by
  constructor
  · intro h x
    by_cases hx : M.point x ∈ A
    · exact ((M.isOpen_points_iff A).mp h.2 x hx).mono fun _ hy => iff_of_true hy hx
    · exact ((M.isOpen_points_iff Aᶜ).mp h.1.isOpen_compl x hx).mono fun _ hy => iff_of_false hy hx
  · intro h
    refine ⟨isOpen_compl_iff.mp ?_, (M.isOpen_points_iff _).mpr ?_⟩
    · exact (M.isOpen_points_iff _).mpr fun x hx => (h x).mono fun _ hy => mt hy.mp hx
    · exact fun x hx => (h x).mono fun _ hy => hy.mpr hx

theorem preconnectedSpace_points_iff : PreconnectedSpace M.Points ↔ M.ClassicallyConnected := by
  rw [preconnectedSpace_iff_clopen]
  simp only [M.isClopen_points_iff]
  rfl

theorem connectedSpace_points_iff : ConnectedSpace M.Points ↔ Nonempty X ∧ M.ClassicallyConnected := by
  rw [connectedSpace_iff_clopen, ← preconnectedSpace_iff_clopen, M.preconnectedSpace_points_iff]
  rfl

theorem compactSpace_points_iff : CompactSpace M.Points ↔ M.ClassicallyCompact := by
  classical
  constructor
  · intro h U hU
    haveI := h
    let W (z : M.Points) := M.value ⁻¹' U (M.value z)
    have hw (z : M.Points) : W z ∈ 𝓝 z :=
      (M.eventually_point_iff (M.value z) (· ∈ W z)).mpr (hU (M.value z))
    obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover W hw
    refine ⟨F.image M.value, fun x => ?_⟩
    have hm : M.point x ∈ ⋃ z ∈ F, W z := by rw [hF]; exact mem_univ _
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp hm
    exact ⟨M.value z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, hx⟩
  · intro h
    refine ⟨isCompact_of_finite_subcover ?_⟩
    intro I U ho hc
    have he (x : X) : ∃ i, M.point x ∈ U i := mem_iUnion.mp (hc (mem_univ _))
    choose i hi using he
    obtain ⟨F, hF⟩ := h (fun x => M.point ⁻¹' U (i x))
      (fun x => (M.isOpen_points_iff _).mp (ho (i x)) x (hi x))
    refine ⟨F.image i, fun z _ => ?_⟩
    obtain ⟨x, hx, hz⟩ := hF (M.value z)
    exact mem_iUnion₂.mpr ⟨i x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hz⟩

end ZilberPink.Coordinates.ProjectiveModel
