import ZilberPink.OrdinaryLimit
import ZilberPink.MarkedLieDescent
import ZilberPink.ZOGermGroup

/-!
# Lie inclusion at an ordinary graph center

The inclusion concerns the arithmetic closure of the base
point. It needs neither a source subvariety nor persistence
for the moving flag.
-/

/-!
## Full Lie descent on the germ in the original marking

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

/-! ## Inclusion from the germ representatives -/

namespace ZilberPink.Coordinates.Variation.MarkedGraph

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Y : Subvariety X} (q : V.MarkedGraph Y)

theorem germ_inclusion_of_representatives (hM : M.StableOverAlgebraics)
    (he : M.arithmeticClosure {q.base 0} = (Y : Set X))
    (hform : RelationsPersist (markingMatrix q.Ψ)) (hb : V.MarkedDescentInput Y q.i (q.base 0))
    (hr : (0 : Vec q.t) ∈ closure {v | q.Representative v}) :
    lie (V.germGroup Y q.i (q.base 0)) ⊆ (rationalCore (tangentMap q.Ψ).range : Set (Mat r)) := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hr
  have hp : Tendsto (q.p ∘ a) atTop (𝓝 0) := by
    simpa only [q.center] using q.holomorphic.continuousAt.tendsto.comp ht
  let t := q.base ∘ q.p ∘ a
  have ht' : Tendsto (M.chart q.j ∘ t) atTop (𝓝 (M.chart q.j (q.base 0))) :=
    q.analytic.continuousAt.tendsto.comp hp
  have hfib := eventually_range_derivativeAt_eq q.marking q.identity hform
  obtain ⟨s,hj,hs,hq,hy,hl⟩ := q.exists_approximants hM ht' (by
    filter_upwards [hp.eventually q.chart,ht.eventually hfib] with i hi hm
    obtain ⟨he,W,hw,hd,hx,G,hG,hlie,hnear⟩ := ha i
    exact ⟨hi,W,hw,hd,hx,G,hG,hlie.trans (hm he).le,hnear⟩)
  exact V.marked_lie_descent_germ hM q.mem hb he q.chart.self_of_nhds hj hs hq hy
    (rationalCore_bracket_of_generic q.identity q.marking hform) hl

end ZilberPink.Coordinates.Variation.MarkedGraph
