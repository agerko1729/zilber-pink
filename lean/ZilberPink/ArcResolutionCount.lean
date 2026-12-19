import ZilberPink.ArcResolutionClosed
import ZilberPink.ExactBoundaryClasses
import ZilberPink.BoundaryCounts

/-!
# Algebraic bounded Hodge class counts from resolution of scalar analytic germs
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open ArcResolution ComplexGerms JointCusp
namespace Variation
variable (V : Variation M r)

theorem torusTest_classCount (hw : V.weight = 0) (K l : ℕ) : M.TorusTest {x | l ≤ V.classCount K x} := by
  intro k hk f hf
  let g := fun u : Vec k × Vec 0 => f u.1
  obtain ⟨P⟩ := V.exists_powerCusp (f := g) hk (by
    intro u hu _
    have hm : u.1 ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr
      ((pi_norm_lt_iff zero_lt_one).mpr fun i => (hu i).2)
    intro d q hq he
    exact hf u.1 hm (fun i => (hu i).1) (Prod.fst ∘ q) (analyticAt_fst.comp hq) (congrArg Prod.fst he))
  let a := fun u : Vec k => (u,(0:Vec 0))
  have ha : AnalyticAt ℂ a 0 := analyticAt_id.prod analyticAt_const
  refine ⟨_,(P.filled_count hw (P.bounded hw hk) K l).preimage ha rfl,?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  change l ≤ V.classCount K (f y) ↔ divisor (a y) = 0 ∨ l ≤ V.classCount K (f y)
  exact ⟨Or.inr,fun he => he.resolve_left (divisor_ne.mpr hy)⟩

variable [IrreducibleSpace X] (hs : M.Smooth) (hr : Resolves)
include hs hr

theorem isClosed_count_of_resolution (hw : V.weight = 0) (K l : ℕ) :
    IsClosed {x | l ≤ V.classCount K x} :=
  (V.torusTest_classCount hw K l).isClosed hr fun _ hn =>
    (ProjectiveModel.PlotAnalyticSet.local_equations (V.analytic_classCount hw K l) hs.2).near_compl hn

theorem boundedComponents_of_resolution (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_closed_counts hw hs.2 (V.isClosed_count_of_resolution hs hr hw)

theorem closedTransported_of_resolution : V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_boundedComponents
    fun m k => (V.tensorVariation m k).boundedComponents_of_resolution hs hr rfl)

end Variation
end
end ZilberPink.Coordinates
