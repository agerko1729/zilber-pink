import ZilberPink.ZLHorizontal
import ZilberPink.AAKBasis
import ZilberPink.AAEJacobian

/-!
# The normalized tangent bases satisfy the connection equations
-/

namespace ZilberPink.Coordinates

open Filter Precision Separation MvPolynomial
open scoped Topology
noncomputable section

namespace FrameTuple

def baseMatrix (n r : ℕ) : Matrix (Fin n) (Fin (n+r*r)) ℂ :=
  LinearMap.toMatrix' (Locus.selectMap (Fin.castAdd (r*r))).toLinearMap

theorem mulVec_baseMatrix (n r : ℕ) (v : Vec (n+r*r)) :
    (baseMatrix n r).mulVec v = base n r v := LinearMap.toMatrix'_mulVec _ _

end FrameTuple

namespace Variation.ArithmeticPatch

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

def graph (y : X) := D.lift (M.chart L.j y)

theorem germAnalytic_graph : M.GermAnalytic D.graph x := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have ha : AnalyticAt ℂ D.lift (M.chart L.j x) := FrameTuple.analytic_pack analyticAt_id
    (fun i j => (D.analytic i j).comp_of_eq L.analytic L.origin)
  exact (ProjectiveModel.germAnalytic_chart hj).comp ha

theorem graph_projection (y : X) : (FrameTuple.baseMatrix n r).mulVec (D.graph y) = M.chart L.j y := by
  rw [FrameTuple.mulVec_baseMatrix,graph,lift,FrameTuple.base_pack]

theorem graph_horizontal {b : ℕ} {A : Matrix (Fin b) (Fin (n+r*r)) (JetRing (n+r*r))}
    (hA : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ u, (A.map (eval (D.packedGraph t))).mulVec (fderiv ℂ D.packedGraph t u) = 0) :
    M.Near x (fun y => ∀ (k : ℕ) (Z : Subvariety X) (B : M.ImmersedPlot Z y k)
      (s : Fin k → Fin n) (W : Matrix (Fin (n+r*r)) (Fin k) ℂ),
      B.GraphBasis L.j D.graph (FrameTuple.baseMatrix n r) s W → A.map (eval (D.graph y)) * W = 0) := by
  let p := L.q ∘ M.chart L.j
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have hp : M.GermAnalytic p x := (ProjectiveModel.germAnalytic_chart hj).comp L.analytic
  have ht : Tendsto (p ∘ M.value) (𝓝 (M.point x)) (𝓝 0) := by
    simpa only [p,Function.comp_apply,ProjectiveModel.value_point,L.origin] using hp.continuousAt.tendsto
  have he : M.Near x (fun y => D.graph y = D.packedGraph (p y)) := by
    apply L.recovers.mono
    intro y hy
    simp only [graph,lift,packedGraph,p,Function.comp_apply,(hy (Set.mem_univ _)).2]
  have ha : AnalyticAt ℂ D.packedGraph 0 :=
    FrameTuple.analytic_pack (L.plot.analytic_chart L.chart.self_of_nhds) D.analytic
  have h : M.Near x (fun y => AnalyticAt ℂ D.packedGraph (p y) ∧
      ∀ u, (A.map (eval (D.packedGraph (p y)))).mulVec (fderiv ℂ D.packedGraph (p y) u) = 0) :=
    (M.eventually_point_iff x _).mp (ht.eventually (ha.eventually_analyticAt.and hA))
  refine (he.near.and (hp.near.and h)).mono fun y hy k Z B s W hW => ?_
  have hh : M.Near (B.g 0) (fun t => D.graph t = D.packedGraph (p t)) := by rw [B.center]; exact hy.1
  have hg : D.graph ∘ B.g =ᶠ[𝓝 0] D.packedGraph ∘ (p ∘ B.g) := B.plot.eventually_of_near hh
  have hp' := (B.center.symm ▸ hy.2.1).plot B.plot
  have ha' : AnalyticAt ℂ D.packedGraph ((p ∘ B.g) 0) := by
    rw [Function.comp_apply,B.center]
    exact hy.2.2.1
  ext i j
  obtain ⟨t,ht,_⟩ := hW.lifts j
  change (A.map (eval (D.graph y))).mulVec (W.col j) i = 0
  rw [hy.1.self,ht,hg.fderiv_eq,fderiv_comp _ ha'.differentiableAt hp'.differentiableAt,
    ContinuousLinearMap.comp_apply,Function.comp_apply,B.center,hy.2.2.2]
  rfl

end Variation.ArithmeticPatch
end
end ZilberPink.Coordinates
