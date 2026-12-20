import ZilberPink.TubeModelPlots
import ZilberPink.TubePathPlot
import ZilberPink.TubeInductionConclusion

/-!
# A persistent moving system has horizontal equivariant flags on the entire tube
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open TubeModel Configuration Equations.Filtered Equations.Filtered.Exceptional
namespace VerticalLift
variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {v : Fin q → RelativeLine.Site ht}
    {F : Family T.M.Points q} {y : T.M.Points} {V : Variation (AffineLine.model (F.X y).P) r}
    {E : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (F.X y).w)}
    (L : F.VerticalLift y V E) (h : Presents v F)
    {j : Fin T.n} {s : Fin q → Fin T.n} (hj : ∀ z, T.M.rep z j ≠ 0)
    (hp : ∀ z, deleted s (T.M.chart j z) = (F.X (T.M.point z)).P)

include hj hp in
theorem hasFlags_of_persistent (m : Persistent (E := E)) : L.HasFlags h := by
  apply L.hasFlags_of_tube h (L.frame m) (L.frame_polarized m) _ (fun k u p => L.frame_deck m u k p)
  intro d f g hf hg he
  let b := F.projection (g 0).proj
  let a : Vec d → T.X := fun z => (f z).val.fst
  have ha : T.M.Plot a := (regular_base v).preservesPlots hf
  have hb (t) : F.projection (g t).proj = T.M.point (a t) := by rw [he];rfl
  have hb₀ : T.M.value b = a 0 := congrArg T.M.value (hb 0)
  obtain ⟨C,hC,_,hD⟩ := model_patch ht T.smooth.2 hj (P := fun z => (F.X z).P) hp (T.M.value b)
  let G := C.D.G ∘ T.M.chart j
  let τ := fun t => (G (a t),AffineLine.coord (f t).val.snd)
  have ht : AnalyticAt ℂ τ 0 := by
    have h₁ := C.D.regular _ C.member
    rw [hC.trans (congrArg (T.M.chart j) hb₀)] at h₁
    change AnalyticAt ℂ C.D.G ((T.M.chart j ∘ a) 0) at h₁
    exact (h₁.comp (ha.analytic_chart (hj _))).prod (plot_coordinate hf)
  have h₀ : (τ 0).1 = C.b := by
    change C.D.G (T.M.chart j (a 0)) = _
    rw [← hb₀,← hC,C.D.inverse _ C.member]
  apply L.horizontal_chart m C h.hasBasis hg ht h₀
  have hi : ∀ᶠ u in 𝓝 b, C.f (G (T.M.value u)) = u := by
    apply C.open_test
    filter_upwards [C.D.openU.mem_nhds C.member] with t ht
    change C.f (C.D.G (T.M.chart j (T.M.value (C.f t)))) = _
    rw [← hD,C.D.inverse _ ht]
  have hv : Tendsto (T.M.point ∘ a) (𝓝 0) (𝓝 b) := by
    rw [show b = T.M.point (a 0) from hb 0]
    exact ha.continuousAt_point.tendsto
  filter_upwards [hv.eventually hi] with t ht
  rw [he]
  exact Prod.ext ht.symm rfl

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
