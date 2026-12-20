import ZilberPink.TubePathMarked

/-!
# Horizontal periods extend across the exceptional parameters
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arithmetic Trace AffineLine
namespace VerticalLift
variable {D} {V : Variation (model (D.X x).P) r}
    {E : V.MonodromySplit (smooth _) (ClosedFamily.mark (D.X x).w)}
    (L : D.VerticalLift x V E)

open Arcs Path.Homotopic.Quotient

open WeightEstimate Equations.Filtered Equations.Filtered.Exceptional Equations.ProjectionPatches
open scoped Matrix.Norms.Frobenius
variable (m : Persistent (E := E)) {k n l : ℕ}
    (A : ParameterBall k n) {s : Fin l → Fin n} {a : Vec k × ℂ}
    {G : Vec k × ℂ → Cover (D := D) (x := x)}

theorem marked_source (hi : a.1 ∈ A.U) (hc : ∀ᶠ t in 𝓝 a, ContinuousAt G t)
    (hu : ∀ᶠ t in 𝓝 a, Above A s G t) :
    MarkedSource 0 E.moving.variation.label (form (E := E)) (L.frame m ∘ G) a := by
  apply HorizontalExtension.markedSource_of_small_product (A.small (small_lowTuples k)) _
    (.of_forall fun _ => L.frame_polarized m _)
  · exact hc.mono fun t ht => (L.continuous_frame m).continuousAt.comp ht
  filter_upwards [(continuous_fst.tendsto a).eventually (A.openU.mem_nhds hi),hc,
    eventually_eventually_nhds.mpr hu] with t ht hc hh he
  exact L.marked_off_low m A ht (fun hb => he ⟨ht,hb⟩) hc hh

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
