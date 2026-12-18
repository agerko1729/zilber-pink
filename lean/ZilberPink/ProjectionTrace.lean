import ZilberPink.Filtered
import ZilberPink.Hodge
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Matrix

/-!
# Constancy of filtered rank for a family of projections

On a preconnected parameter set, the trace of a continuous family
of projections is constant because its possible values form a finite
discrete set. We apply this to the restriction to a fixed invariant
subspace, extending by zero along a fixed complement.
-/

namespace ZilberPink.Coordinates

open Module

variable {r : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X}

/-- Continuity of the matrix entries after application to each fixed
input implies continuity of the trace as an endomorphism of matrices. -/
theorem continuousOn_end_trace (P : X → Mat r →ₗ[ℂ] Mat r)
    (hc : ∀ T i j, ContinuousOn (fun x => P x T i j) S) :
    ContinuousOn (fun x => LinearMap.trace ℂ (Mat r) (P x)) S := by
  have hp (T : Mat r) : ContinuousOn (fun x => P x T) S :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hc T i))
  let b := finBasis ℂ (Mat r)
  simp_rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  apply continuousOn_finsetSum
  intro i _
  exact (b.coord i).continuous_of_finiteDimensional.comp_continuousOn (hp (b i))

/-- The trace of any continuous family of projections into the
indicated spaces detects the common dimension of those spaces. -/
theorem projected_dimension_constant (P : X → Mat r →ₗ[ℂ] Mat r)
    (W : X → Submodule ℂ (Mat r)) (hS : IsPreconnected S)
    (hproj : ∀ x ∈ S, LinearMap.IsProj (W x) (P x))
    (hc : ∀ T i j, ContinuousOn (fun x => P x T i j) S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    finrank ℂ (W x) = finrank ℂ (W y) := by
  let T : Set ℂ := (fun n : ℕ => (n : ℂ)) '' Set.Iic (finrank ℂ (Mat r))
  have ht : T.Finite := (Set.finite_Iic _).image _
  have hm : Set.MapsTo (fun z => LinearMap.trace ℂ (Mat r) (P z)) S T := by
    intro z hz
    exact ⟨finrank ℂ (W z), (W z).finrank_le, (hproj z hz).trace.symm⟩
  have he := hS.constant_of_mapsTo ht.isDiscrete (continuousOn_end_trace P hc) hm hx hy
  change LinearMap.trace ℂ (Mat r) (P x) = LinearMap.trace ℂ (Mat r) (P y) at he
  rw [(hproj x hx).trace, (hproj y hy).trace] at he
  exact Nat.cast_injective he

/-- If a family of idempotents preserves a fixed subspace, the
dimension of that subspace modulo the kernel stays constant. Only
pointwise continuity on the preconnected parameter set is needed. -/
theorem rank_constant_of_projection (U : Submodule ℂ (Mat r)) (P : X → Mat r →ₗ[ℂ] Mat r)
    (hS : IsPreconnected S) (hid : ∀ x ∈ S, ∀ T, P x (P x T) = P x T)
    (hu : ∀ x ∈ S, ∀ T ∈ U, P x T ∈ U)
    (hc : ∀ T i j, ContinuousOn (fun x => P x T i j) S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    Filtered.rank (P x).ker U = Filtered.rank (P y).ker U := by
  obtain ⟨V, hV⟩ := U.exists_isCompl
  let π := U.projection V hV
  let Q := fun z => (P z).comp π
  have hproj (z : X) (hz : z ∈ S) : LinearMap.IsProj (U.map (P z)) (Q z) := by
    constructor
    · intro T
      exact ⟨π T, Submodule.projection_apply_mem hV T, rfl⟩
    · rintro _ ⟨T, hT, rfl⟩
      have hh : π (P z T) = P z T := Submodule.projection_apply_left hV ⟨_, hu z hz T hT⟩
      change P z (π (P z T)) = P z T
      rw [hh, hid z hz]
  have he := projected_dimension_constant Q (fun z => U.map (P z)) hS hproj
    (fun T i j => hc (π T) i j) hx hy
  change finrank ℂ (U.map (P x)) = finrank ℂ (U.map (P y)) at he
  have h₁ := Filtered.map_add_kernel (P x) U
  have h₂ := Filtered.map_add_kernel (P y) U
  unfold Filtered.rank
  omega

end ZilberPink.Coordinates
