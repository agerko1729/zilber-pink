import ZilberPink.ChartSpecialization
import ZilberPink.LieApproximation
import ZilberPink.LocalGroupContainment
import ZilberPink.MarkingRank

/-!
# From graph representatives to the ordinary comparison (§8.1)

We work in the chart of the ordinary frame locus. Nearby
identity-fiber representatives must come with arithmetic base
loci and a local group bound realized in the differential at
the representative. The Lie bound at the original point and
the sequence of algebraic points are conclusions.
-/

namespace ZilberPink.Coordinates.Variation.MarkedGraph

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Z Y : Subvariety X} (q : V.MarkedGraph Y)

/-- The submersion input is only used in this direction.
The point group at the representative may be smaller than G. -/
def Representative (v : Vec q.t) : Prop :=
  q.Ψ v = 1 ∧ ∃ W : Subvariety X, W ≤ Y ∧ Chow.DefinedOverAlgebraics M.chow (W : Set X) ∧
    q.base (q.p v) ∈ (W : Set X) ∧ ∃ (G : Set (Mat r)) (hG : RationalGroup G),
      lieSpace hG ≤ (derivativeAt q.Ψ v).range ∧
      M.Near (q.base (q.p v)) (fun y => y ∈ (W : Set X) →
        y ∈ V.patch q.i ∧ V.markedGroup q.i y ⊆ G)

/-- The local group bound can be supplied by a generic
marked point of a local plot of the arithmetic locus. -/
theorem representative_of_plot (v : Vec q.t) (he : q.Ψ v = 1)
    (W : Subvariety X) (hw : W ≤ Y) (hd : Chow.DefinedOverAlgebraics M.chow (W : Set X))
    {s : ℕ} (P : M.LocalPlot (W : Set X) (q.base (q.p v)) s)
    (hi : q.base (q.p v) ∈ V.patch q.i) {G : Set (Mat r)} (hG : RationalGroup G)
    (hl : lieSpace hG ≤ (derivativeAt q.Ψ v).range)
    {U : Set (Vec s)} (hU : U ∈ 𝓝 0)
    (hg : Dense {t : U | P.g t ∈ V.patch q.i ∧ V.markedGroup q.i (P.g t) ⊆ G}) :
    q.Representative v :=
  ⟨he, W, hw, hd, P.center ▸ P.lands.self_of_nhds, G, hG, hl,
    V.near_markedGroup_of_dense P hi hG hU hg⟩

/-- A sufficient source of the ordinary input. The manuscript
uses finite-precision comparison at a constant point for this step.
Existence of the representatives is still a premise. -/
theorem ordinaryInput_of_identity_fiber [IrreducibleSpace X]
    (hM : M.StableOverAlgebraics) (hx : q.base 0 ∈ (Z : Set X))
    (he : M.arithmeticClosure {q.base 0} = (Y : Set X))
    (hflag : RelationsPersist q.flagFrame) (hform : RelationsPersist (markingMatrix q.Ψ))
    (hgraph : ∃ u : Vec (Order.height Z).toNat → Vec q.t,
      AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧ (∀ᶠ v in 𝓝 0, q.Ψ (u v) = 1) ∧
        (∀ᶠ v in 𝓝 0, q.base (q.p (u v)) ∈ (Z : Set X)) ∧
        Function.Injective (fderiv ℂ (q.p ∘ u) 0))
    (hs : ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative Y q.i (q.base 0) K)
    (hr : (0 : Vec q.t) ∈ closure {v | q.Representative v}) :
    q.OrdinaryInput Z := by
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp hr
  have hp : Tendsto (q.p ∘ a) atTop (𝓝 0) := by
    simpa only [q.center] using q.holomorphic.continuousAt.tendsto.comp ht
  let t := q.base ∘ q.p ∘ a
  have hb : Tendsto (M.chart q.j ∘ t) atTop (𝓝 (M.chart q.j (q.base 0))) :=
    q.analytic.continuousAt.tendsto.comp hp
  refine ⟨hx, he, hflag, hform, hgraph, hs, q.exists_approximants hM hb ?_⟩
  have hfib := eventually_range_derivativeAt_eq q.marking q.identity hform
  filter_upwards [hp.eventually q.chart, ht.eventually hfib] with i hi hm
  obtain ⟨he, W, hw, hd, hx, G, hG, hlie, hnear⟩ := ha i
  exact ⟨hi, W, hw, hd, hx, G, hG, hlie.trans (hm he).le, hnear⟩

end ZilberPink.Coordinates.Variation.MarkedGraph
