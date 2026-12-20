import ZilberPink.LowFamilyAtlas
import ZilberPink.SmoothImmersion
import ZilberPink.AAKVelocity
import ZilberPink.ArithmeticLine
import ZilberPink.SPProductPlot

/-!
# The arithmetic specialization property in any chosen affine chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Fuchsian.Infinitesimal.Equations
open ProjectionPatches Filtered.Exceptional

namespace Configuration

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {k n q : ℕ}
    {M : ProjectiveModel X n} {x : X} {j : Fin n} (A : M.ImmersedPlot (whole X) x k)

theorem range_near (W : Set (Vec k)) (hW : W ∈ 𝓝 0) : (M.point ∘ A.g) '' W ∈ 𝓝 (M.point x) := by
  have he := A.germAnalytic_parameters.continuousAt.tendsto
  simp only [comp_apply,M.value_point,A.origin] at he
  have h : ∀ᶠ t in 𝓝 (M.point x), A.g (A.q (M.chart A.j (M.value t))) = M.value t :=
    (M.eventually_point_iff _ _).mpr (A.recovers.mono fun _ h => (h (mem_univ _)).2)
  filter_upwards [he.eventually hW,h] with t ht hg
  exact ⟨_,ht,congrArg M.point hg⟩

theorem plot_continuous : ∀ᶠ t in 𝓝 0, ContinuousAt (M.point ∘ A.g) t := by
  filter_upwards [A.plot.eventually_plot] with t ht
  have h : ContinuousAt (fun v : Vec k => v - t) t := continuousAt_id.sub continuousAt_const
  simpa only [comp_def,add_sub_cancel] using ht.continuousAt_point.comp_of_eq h (sub_self t)

theorem exists_projection (hM : M.StableOverAlgebraics) (hj : ∀ z, M.rep z j ≠ 0) :
    ∃ G : Vec n → Vec k,
      ∀ᶠ t in 𝓝 0, let g := M.chart j ∘ A.g
        G (g t) = t ∧ AnalyticAt ℂ G (g t) ∧
        ∀ᶠ z in 𝓝 (g t), z ∈ parameterClosure (g t) → g (G z) = z := by
  obtain ⟨G,hG,hq⟩ := A.germAnalytic_parameters.in_chart (hj x)
  have he : M.Near x (fun y => A.g (G (M.chart j y)) = y) := by
    refine (hq.and A.recovers).mono ?_
    rintro y ⟨hy,hr⟩
    rw [← hy]
    exact (hr (mem_univ _)).2
  obtain ⟨W,hW,hw⟩ := he.in_chart (hj x)
  have ht := (A.plot.analytic_chart (hj (A.g 0))).continuousAt.tendsto
  simp only [comp_apply,A.center] at ht
  have hv : ∀ᶠ t in 𝓝 0, A.q (M.chart A.j (A.g t)) = G (M.chart j (A.g t)) :=
    A.plot.eventually_of_near (by rw [A.center];exact hq)
  refine ⟨G,?_⟩
  filter_upwards [hv,A.eventually_parameters,ht.eventually hG.eventually_analyticAt,
    ht.eventually (eventually_eventually_nhds.mpr hW)] with t hv hp ha hh
  refine ⟨hv.symm.trans hp,ha,?_⟩
  have hu := hM.eventually_chart_of_specializes M.definedOverAlgebraics_univ (mem_univ (A.g t)) (hj _)
  filter_upwards [hh,hu] with z hz hu hs
  obtain ⟨y,_,hy,rfl⟩ := hu (mem_parameterClosure.mp hs)
  exact congrArg (M.chart j) (hw y hy hz)

end Configuration
end
end ZilberPink.Coordinates
