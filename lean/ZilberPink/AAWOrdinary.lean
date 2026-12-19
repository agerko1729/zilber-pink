import ZilberPink.AAWInputs
import ZilberPink.ZOPatch

/-!
# Constant samples give ordinary descent on the same graph

Comparison for nearby constant sequences on one patch suffices
for the ordinary condition. No bound on the arithmetic heights
of the original points is needed.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d}

namespace ArithmeticPatch

variable (D : V.ArithmeticPatch L) {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : X}

theorem lowComparisonAt_of_constant (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (h : D.HasDisplacedLie I u g (fun _ => y)) : D.LowComparisonAt (M.chart L.j y) := by
  letI := M.t1
  obtain ⟨v,hv,he,hg,N,B,hB⟩ := h
  refine ⟨I,u,g,v,⟨hu,he,hg⟩,hv,N,B,?_⟩
  filter_upwards [hB,N.system.zero] with a ha hn T hT
  obtain ⟨t,ht,he⟩ := ha hT
  refine ⟨t,?_,he⟩
  exact ((N.chart a).tangent_iff hn t).mpr ((PrimeChart.mem_zariskiTangent _ _ _).mp ht)

/-- The scales and ultrafilters for constant sequences can be
chosen separately at each nearby point of the input. -/
def NearbyConstants (A : Set X) : Prop :=
  M.Near x (fun y => y ∈ A → ∃ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ),
    (0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) ∧ D.HasDisplacedLie I u g (fun _ => y))

theorem hasLowComparisons_of_nearbyConstants (hM : M.StableOverAlgebraics)
    {Z : Subvariety X} {A : Set X} (hz : (Z : Set X) ⊆ A) (h : D.NearbyConstants A) :
    D.HasLowComparisons hM Z := by
  let P := fun y => y ∈ A → ∃ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ),
    (0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) ∧ D.HasDisplacedLie I u g (fun _ => y)
  have hP : M.Near (L.g 0) P := by rw [L.center]; exact h
  have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := L.origin ▸ L.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually (L.plot.eventually_of_near hP)] with w hw hy he _
  obtain ⟨I,u,g,hu,hg⟩ := hw (hz hy)
  rw [← he]
  exact D.lowComparisonAt_of_constant hu hg

end ArithmeticPatch

theorem optimum_defined_of_nearbyConstants (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A) {Z : Subvariety X}
    (hz : Z ∈ optima V.data.e (inside A)) (ht : V.ClosedTensorOrbits ∨ sdim (hM.envelope Z) ≤ 1)
    (h : ∀ x ∈ (Z : Set X), ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L),
      D.NearbyConstants A) : Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  apply optimum_defined_of_patches hM Z hs hA hz ht isClosed_empty
    (fun he => Z.isIrreducible.1.ne_empty (Set.subset_empty_iff.mp he))
  intro x hx _
  obtain ⟨d,L,D,hD⟩ := h x hx
  exact ⟨d,L,D,D.hasRepresentatives_of_low hM Z (D.hasLowComparisons_of_nearbyConstants hM hz.1 hD)⟩

end ZilberPink.Coordinates.Variation
