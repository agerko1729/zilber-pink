import ZilberPink.OrdinaryLimit
import ZilberPink.ZOFull

/-!
# Lie inclusion at an ordinary graph center

The inclusion concerns the arithmetic closure of the base
point. It needs neither a source subvariety nor persistence
for the moving flag.
-/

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
