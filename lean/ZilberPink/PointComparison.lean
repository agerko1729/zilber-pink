import ZilberPink.ArithmeticLine
import ZilberPink.CurveCriterion
import ZilberPink.GraphSpread
import ZilberPink.IdentityFamily

/-!
# A comparison family for any point

The auxiliary variation is constant with the polarized splitting
at the given point. Its input is an algebraic point of the affine
line. The original point need not be algebraic.
-/

namespace ZilberPink.Coordinates

open Set

namespace IdentityFamily

variable {X Y : Type} [TopologicalSpace X] [T1Space X]

private theorem inside_point (x : X) : inside {x} = {point x} := by
  ext Z
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Z.isIrreducible.nonempty
    have he : y = x := h hy
    exact le_antisymm h (singleton_subset_iff.mpr (he ▸ hy))
  · rintro rfl
    exact Subset.rfl

private theorem dim_point (x : X) : sdim (point x) = 0 := by
  have hm : IsMin (point x) := by
    intro Z h
    have h' : Z ∈ inside {x} := h
    rw [inside_point] at h'
    exact (mem_singleton_iff.mp h').ge
  rw [sdim, Order.height_eq_zero.mpr hm]
  rfl

private def pointCoordinates (x : X) (y : Y) : PowerCoordinates (FiberPower.Points Unit X) Y {y} where
  ambient := {((), [x])}
  q _ := y
  injective := by rintro _ rfl _ rfl _; rfl
  image := image_singleton

private theorem pointPull [TopologicalSpace Y] [T1Space Y] (x : X) (y : Y) :
    (pointCoordinates x y).pull (point y) = FiberPower.box () [(point x : Set X)] := by
  change {((), [x])} ∩ (fun _ => y) ⁻¹' {y} = FiberPower.box () [{x}]
  ext
  simp [FiberPower.box, FiberPower.step, FiberPower.extend, eq_comm]

end IdentityFamily

namespace Variation

open IdentityFamily

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem comparisonFamily_point (hs : M.Smooth) (x : X) : Nonempty (ComparisonFamily V {x}) := by
  letI := M.t1
  let N := AffineLine.model ∅
  let W := constantVariation N V.weight V.label (V.Q x) (V.H x x) (V.polarized x x (V.covers x))
  obtain ⟨y, _, e⟩ := W.exists_graphEstimates_singleton AffineLine.stable
  refine ⟨ofPower V hs isClosed_singleton ?_⟩
  refine
    { X := AffineLine.Space ∅
      n := 2
      r := r
      M := N
      smooth := AffineLine.smooth ∅
      stable := AffineLine.stable
      W := W
      A := {y}
      coordinates := pointCoordinates x y
      loci := ?_
      orbit := ?_
      dim := ?_
      cost := fun _ => 2
      basisCost := fun _ => 2
      graphs := e.optimal }
  · change _ = (family V {x}).power 1
    rw [power_one_eq, inside_point, inside_point, image_singleton, image_singleton, pointPull]
  · rw [inside_point]
    rintro _ rfl
    rw [pointPull, orbit_one, V.domain_point, W.domain_point]
    rfl
  · rw [inside_point]
    rintro _ rfl
    rw [pointPull, dim_one, dim_point, dim_point]

/-- On a curve, only the whole input needs an additional comparison. -/
theorem comparisonFamilies_curve (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hu : Nonempty (ComparisonFamily V univ)) (Z : Subvariety X) :
    Nonempty (ComparisonFamily V (Z : Set X)) := by
  by_cases h : Z = whole X
  · subst Z; exact hu
  letI := M.t1
  obtain ⟨x, rfl⟩ := eq_point_of_lt_curve hs.1 hd h
  exact V.comparisonFamily_point hs x

theorem comparisonFamilies_curve_low_rank (hs : M.Smooth) (h : M.StableOverAlgebraics)
    (hd : sdim (whole X) ≤ 1) (hr : r ≤ 3) (Z : Subvariety X) :
    Nonempty (ComparisonFamily V (Z : Set X)) :=
  V.comparisonFamilies_curve hs hd
    ((V.graphEstimates_low_rank h M.definedOverAlgebraics_univ hr (fun _ => 0)).comparisonFamily hs) Z

end Variation
end ZilberPink.Coordinates
