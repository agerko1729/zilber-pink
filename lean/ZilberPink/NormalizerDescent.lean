import ZilberPink.ComparisonGerm
import ZilberPink.GradeLimit
import ZilberPink.LieNormalizer
import ZilberPink.NormalizingDirections
import ZilberPink.RationalLieCore
import ZilberPink.TensorMarkedDescent

/-!
# Marked descent through the normalizer

Suppose a single complex subspace contains the marked Lie algebras
of the approximating arithmetic points. We require bracket closure
only for its automorphism-invariant part. Marked descent applies to
the rational normalizer of this part, which contains the limiting
grading. The limiting generic directions admit representatives
in the invariant subspace modulo the flag stabilizer.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r d : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {Y : Subvariety X} {x i : X} {j : Fin n}
    {I : Type*} {l : Filter I} [l.NeBot] {t : I → X} {R : Submodule ℂ (Mat r)}

/-- The global tensor-orbit property or the local alternative
for bounded classes at this center suffices for marked descent. -/
def MarkedDescentInput (Y : Subvariety X) (i x : X) : Prop :=
  V.ClosedTensorOrbits ∨ ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative Y i x K

/-- Generic orbit directions modulo the limiting flag stabilizer.
No rationality assumption on the given subspace is needed. -/
theorem marked_lie_descent (hs : M.SmoothOfDim d) (hM : M.StableOverAlgebraics)
    (hi : x ∈ V.patch i)
    (hb : V.MarkedDescentInput Y i x)
    (he : M.arithmeticClosure {x} = (Y : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (ha : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hy : ∀ᶠ s in l, t s ∈ (Y : Set X))
    (hcb : ∀ T ∈ rationalCore R, ∀ U ∈ rationalCore R, T * U - U * T ∈ rationalCore R)
    (hl : ∀ᶠ s in l, lie (V.markedGroup i (t s)) ⊆ (R : Set (Mat r))) :
    let P := parabolicSpace V.label (V.H i x)
    V.data.a Y ≤ Filtered.rank P (rationalCore R) ∧
      ∃ y ∈ (Y : Set X), ∃ hy : y ∈ V.patch i,
        V.markedGroup i x ⊆ V.markedGroup i y ∧ Filtered.rank P (V.chartLieSpace hy) = V.data.a Y ∧
          ∀ T ∈ V.chartLieSpace hy, ∃ U ∈ rationalCore R, T - U ∈ P := by
  let C := rationalCore R
  have hC : RationalSpace C := map_mem_rationalCore R
  have hg := rational_normalizer hC
  have hpatch := (V.openPatch i x hi).eventually_of_chart_tendsto hxj hj ht
  have hsub : ∀ᶠ s in l, lie (V.markedGroup i (t s)) ⊆ (C : Set (Mat r)) := by
    filter_upwards [hl, hpatch] with s h hs'
    exact (V.markedGroup_rational hs').lieSpace_le_rationalCore R h
  have hgrade := V.grade_mem_of_lie_subset hs hi hxj hj ht hsub
  have hm : ∀ᶠ s in l, t s ∈ (Y : Set X) ∧ t s ∈ V.patch i ∧
      V.markedGroup i (t s) ⊆ normalizer C := by
    filter_upwards [hy, hpatch, hsub] with s hys hsi hls
    exact ⟨hys, hsi, pointGroup_subset_normalizer hC hcb (V.polarized i (t s) hsi).basis hls⟩
  obtain ⟨y, hy, hyi, hxy, hle, _, _, hr⟩ :=
    Or.elim hb (fun h => V.marked_descent_of_tensorOrbits hs.smooth hM hi h he hxj hj ht ha hg hm)
      (fun h => V.marked_descent_smooth hs.smooth hM hi h he hxj hj ht ha hg hm)
  have hn : ∀ T ∈ V.chartLieSpace hyi, ∀ U ∈ C, T * U - U * T ∈ C := by
    intro T hT
    exact lie_normalizer_iff.mp (lieSpace_mono (V.markedGroup_rational hyi) hg hle hT)
  have hB := (V.polarized i x hi).basis
  refine ⟨?_, y, hy, hyi, hxy, hr, ?_⟩
  · rw [← hr]
    exact GradeProjection.rank_le_of_normalizes hB hgrade hcb hn
  · exact fun T hT => GradeProjection.exists_of_normalizes hB hgrade (hcb _ hgrade) (hn T hT)

namespace MarkedGraph

variable {V} (q : V.MarkedGraph Y)

/-- The marking derivative need only lift the fixed subspace
modulo the stabilizer. It need not contain the Lie normalizer. -/
theorem lifts_of_lie_limit (hs : M.SmoothOfDim d) (hM : M.StableOverAlgebraics)
    (hb : V.MarkedDescentInput Y q.i (q.base 0))
    (he : M.arithmeticClosure {q.base 0} = (Y : Set X))
    (hj : ∀ᶠ s in l, M.rep (t s) q.j ≠ 0)
    (ht : Tendsto (M.chart q.j ∘ t) l (𝓝 (M.chart q.j (q.base 0))))
    (ha : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hy : ∀ᶠ s in l, t s ∈ (Y : Set X))
    (hcb : ∀ T ∈ rationalCore R, ∀ U ∈ rationalCore R, T * U - U * T ∈ rationalCore R)
    (hl : ∀ᶠ s in l, lie (V.markedGroup q.i (t s)) ⊆ (R : Set (Mat r)))
    (hlift : ∀ T ∈ rationalCore R, ∃ v,
      T - tangent q.Ψ v ∈ parabolicSpace V.label (V.H q.i (q.base 0))) :
    q.Lifts := by
  obtain ⟨_, y, hy, hi, hxy, hr, h⟩ := V.marked_lie_descent hs hM q.mem hb he
    q.chart.self_of_nhds hj ht ha hy hcb hl
  refine ⟨y, hy, hi, hxy, hr, fun T hT => ?_⟩
  obtain ⟨U, hU, hTU⟩ := h T hT
  obtain ⟨v, hv⟩ := hlift U hU
  refine ⟨v, ?_⟩
  simpa only [sub_add_sub_cancel] using (parabolicSpace V.label (V.H q.i (q.base 0))).add_mem hTU hv

end MarkedGraph
end ZilberPink.Coordinates.Variation
