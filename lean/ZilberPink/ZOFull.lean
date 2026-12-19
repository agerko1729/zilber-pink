import ZilberPink.MarkedLieDescent
import ZilberPink.ZOGermGroup

/-!
# Full Lie descent on the germ in the original marking

The Lie bound applies to the intersection of all local group
bounds, independently of any choice of generic point or path.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y : Subvariety X} {x i : X} {j : Fin n}
    {I : Type*} {l : Filter I} [l.NeBot] {t : I → X} {R : Submodule ℂ (Mat r)}

theorem marked_lie_descent_germ (hM : M.StableOverAlgebraics)
    (hi : x ∈ V.patch i) (hb : V.MarkedDescentInput Y i x)
    (he : M.arithmeticClosure {x} = (Y : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (ha : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hy : ∀ᶠ s in l, t s ∈ (Y : Set X))
    (hcb : ∀ T ∈ rationalCore R, ∀ U ∈ rationalCore R, T * U - U * T ∈ rationalCore R)
    (hl : ∀ᶠ s in l, lie (V.markedGroup i (t s)) ⊆ (R : Set (Mat r))) :
    lie (V.germGroup Y i x) ⊆ (rationalCore R : Set (Mat r)) := by
  obtain ⟨G,hg,hG,hsub⟩ := MatrixWords.exists_group_of_point_lie V.weight V.label hcb
  have hpatch := (V.openPatch i x hi).eventually_of_chart_tendsto hxj hj ht
  have hm : ∀ᶠ s in l, t s ∈ (Y : Set X) ∧ t s ∈ V.patch i ∧ V.markedGroup i (t s) ⊆ G := by
    filter_upwards [hy,hpatch,hl] with s hy hi hl
    exact ⟨hy,hi,hsub _ (V.polarized _ _ hi).basis hl⟩
  have hlocal : V.GroupGerm Y i G x := by
    rcases hb with hb | hb
    · have hp := V.near_markedGroup_of_tensorOrbits hM hi hb he hxj hj ht ha hg hm
      exact ((V.openPatch i x hi).and hp).mono fun _ h hY => ⟨h.1,h.2 hY⟩
    have hp := V.near_markedGroup_of_limit hM hb he hxj hj ht ha hg hm
    exact ((V.openPatch i x hi).and hp).mono fun _ h hY => ⟨h.1,h.2 hY h.1⟩
  obtain ⟨d,hP⟩ := hM.localPlot_arithmeticClosure x
  rw [he] at hP
  obtain ⟨P⟩ := hP
  obtain ⟨y,_,hy,heq,_⟩ := V.germGroup_attained P hi
  have hle := V.germGroup_subset hlocal
  rw [heq] at hle ⊢
  exact (lieSpace_mono (V.markedGroup_rational hy) hg hle).trans hG

end ZilberPink.Coordinates.Variation
