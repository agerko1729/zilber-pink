import ZilberPink.TubePathFilled
import ZilberPink.TubePathChart

/-!
# Descent to analytic plots by a local inverse of the path projection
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

variable {d : ℕ} {g : Vec d → Cover (D := D) (x := x)} {τ : Vec d → Vec k × ℂ}
    (C : Configuration.Patch (fun y => (D.X y).P) (D.projection (g 0).proj) k n l)

theorem horizontal_chart (hb : HasBasis D.Tube) (hg : ContinuousAt g 0)
    (ht : AnalyticAt ℂ τ 0) (h₀ : (τ 0).1 = C.b)
    (hp : ∀ᶠ t in 𝓝 0, (g t).proj.val = (C.f (τ t).1,(τ t).2)) :
    ∃ J, HorizontalFrame E.moving.variation.label (L.frame m ∘ g) J := by
  obtain ⟨e,he,he'⟩ := (PathCover.isCoveringMap hb (D.mark x)).isLocalHomeomorph (g 0)
  let u := fun t : Vec k × ℂ => (C.f t.1,t.2)
  let f := D.place ∘ u
  let G := e.symm ∘ f
  have hy : (τ 0).1 ∈ C.D.U := h₀.symm ▸ C.member
  have hi : ∀ᶠ t in 𝓝 (τ 0), t.1 ∈ C.D.U := (continuous_fst.tendsto _).eventually (C.D.openU.mem_nhds hy)
  have hc : ∀ᶠ t in 𝓝 (τ 0), ContinuousAt u t := hi.mono fun t h =>
    ((C.continuous _ h).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have ha : u (τ 0) = (g 0).proj.val := hp.self_of_nhds.symm
  have ho : ∀ᶠ t in 𝓝 (τ 0), u t ∈ D.ordinary :=
    hc.self_of_nhds.eventually (D.open_ordinary.mem_nhds (ha.symm ▸ (g 0).proj.property))
  have hf : ∀ᶠ t in 𝓝 (τ 0), ContinuousAt f t :=
    (ho.and hc).mono fun t h => (D.place_continuousAt h.1).comp h.2
  have hf' : f (τ 0) = e (g 0) := by rw [show f (τ 0) = D.place (u (τ 0)) from rfl,ha,D.place_val,he']
  have hn := hf.self_of_nhds.eventually (e.open_target.mem_nhds (hf'.symm ▸ e.map_source he))
  have hG : ∀ᶠ t in 𝓝 (τ 0), ContinuousAt G t :=
    (hn.and hf).mono fun t h => (e.symm.continuousAt h.1).comp h.2
  have hu : ∀ᶠ t in 𝓝 (τ 0), Above C.D C.s G t := by
    filter_upwards [hi,ho,hn] with t ht ho hn
    have hz : (G t).proj.val = u t := by
      rw [he',show e (G t) = f t from e.right_inv hn]
      exact D.val_place ho
    change deleted _ _ = (D.X (G t).proj.val.1).P ∧ _
    rw [hz]
    exact ⟨C.deleted_eq t.1 ht,rfl⟩
  have hh := (L.marked_source m C.D hy hG hu).comp ht
  have hk : (L.frame m ∘ G) ∘ τ =ᶠ[𝓝 0] L.frame m ∘ g := by
    filter_upwards [hg.eventually (e.open_source.mem_nhds he),hp] with t he hp
    change L.frame m (e.symm (D.place (C.f (τ t).1,(τ t).2))) = _
    rw [← hp,D.place_val,he',e.left_inv he]
    rfl
  exact (hh.of_eventuallyEq hk).2 id analyticAt_id rfl

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
