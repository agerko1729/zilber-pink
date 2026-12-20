import ZilberPink.BBTExistRatio
import ZilberPink.EllipticModularGraphs

/-!
# Holomorphic functions with closed algebraic fibers are regular

The base is smooth and irreducible. The algebraicity of the graph
supplies generic rationality, and local divisibility removes any
indeterminacy at the remaining points.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set MvPolynomial
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {f : X → ℂ}

theorem regular_of_analytic_graph (hs : M.Smooth) (hf : ∀ x, M.GermAnalytic f x)
    (hg : IsClosed (M.scalarGraph f)) :
    M.RegularInCharts (AffineLine.model ∅) (fun x => AffineLine.of (f x) (by simp)) := by
  intro x
  obtain ⟨j,a,b,hj,hb,he⟩ := ratio_of_analytic_graph hs hf hg x
  let C := {y | M.rep y j ≠ 0 → eval (M.chart j y) b = 0}
  refine ⟨Cᶜ,j,0,![1,a],![1,b],(M.isClosed_chart_equation j b).isOpen_compl,fun h => hb (h hj),?_⟩
  intro y hy
  have h₁ : M.rep y j ≠ 0 := fun h => hy fun hn => (hn h).elim
  have h₂ : eval (M.chart j y) b ≠ 0 := fun h => hy fun _ => h
  refine ⟨h₁,one_ne_zero,fun k => ?_⟩
  rw [AffineLine.chart_zero,AffineLine.coord_of]
  fin_cases k
  · simp
  · exact ⟨h₂,(eq_div_iff h₂).mpr ((mul_comm _ _).trans (he y h₁).symm)⟩

theorem regular_of_analytic_closed_fibers (hs : M.Smooth) (hf : ∀ x, M.GermAnalytic f x)
    (hc : ∀ c, IsClosed (f ⁻¹' {c})) :
    M.RegularInCharts (AffineLine.model ∅) (fun x => AffineLine.of (f x) (by simp)) :=
  regular_of_analytic_graph hs hf (isClosed_graph_of_closed_fibers hf hc)

end
end ZilberPink.Coordinates.ProjectiveModel
