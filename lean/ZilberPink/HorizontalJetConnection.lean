import ZilberPink.AAYGraph
import ZilberPink.AAKHorizontal

/-!
# Polynomial connection rows on and off the horizontal graph

The same low rows annihilate the sampled velocities and
test the discrepancy differential at a comparison center.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


local notation "π" => FrameTuple.base n r

theorem near_graph_one : M.Near x (fun y => D.marking (D.graph y) = 1) := by
  apply (M.eventually_point_iff x (fun t => D.marking (D.graph (M.value t)) = 1)).mp
  filter_upwards [D.germAnalytic_graph.continuousAt.tendsto.eventually D.near_marking_eq_one] with y h
  exact h.mpr (congrArg D.lift (FrameTuple.base_pack _ _))

theorem graph_connection (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) :
    ∀ᶠ a in (I : Filter ℕ), ∀ k (Z : Subvariety X) (B : M.ImmersedPlot Z (y a) k)
      (s : Fin k → Fin n) (W : Matrix (Fin ν) (Fin k) ℂ),
      B.GraphBasis L.j D.graph (FrameTuple.baseMatrix n r) s W →
      D.connectionRows (D.graph (y a)) * W = 0 := by
  let p := parameter (L := L) (r := r)
  let F := M.chart L.j ∘ L.g
  let P := Locus.selectMap (Fin.castAdd (r*r) : Fin n → Fin ν)
  have hz : Tendsto (D.graph ∘ y) (I : Filter ℕ) (𝓝 (D.graph x)) := D.germAnalytic_graph.continuousAt.tendsto.comp hy
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp hz
  have hF : AnalyticAt ℂ F 0 := L.plot.analytic_chart L.chart.self_of_nhds
  filter_upwards [D.near_represents.near.eventually_of_tendsto hy,D.near_graph_one.near.eventually_of_tendsto hy,
    D.germAnalytic_graph.near.eventually_of_tendsto hy,hz.eventually D.near_marking_differential,
    hz.eventually D.marking_analytic.eventually_analyticAt,hz.eventually D.parameter_analytic.eventually_analyticAt,
    ht.eventually hF.eventually_analyticAt] with a hb he ha hv hφ hp hF k Z B s W hW
  let C := D.graph ∘ B.g
  have hC : AnalyticAt ℂ C 0 := (B.center.symm ▸ ha).plot B.plot
  have h₀ : C 0 = D.graph (y a) := congrArg D.graph B.center
  have heq : (F ∘ p) ∘ C =ᶠ[𝓝 0] P ∘ C := by
    have hh : M.Near (B.g 0) (fun t => RepresentsBase (L := L) (D.graph t)) := by rw [B.center]; exact hb
    exact B.plot.eventually_of_near hh
  have hEq : D.marking ∘ C =ᶠ[𝓝 0] fun _ => 1 := by
    have hh : M.Near (B.g 0) (fun t => D.marking (D.graph t) = 1) := by rw [B.center]; exact he
    exact B.plot.eventually_of_near hh
  change AnalyticAt ℂ D.marking (D.graph (y a)) at hφ
  change AnalyticAt ℂ p (D.graph (y a)) at hp
  change AnalyticAt ℂ F (p (D.graph (y a))) at hF
  have hd := heq.fderiv_eq (𝕜 := ℂ)
  have hf : DifferentiableAt ℂ (F ∘ p) (C 0) := h₀.symm ▸ (hF.comp hp).differentiableAt
  rw [fderiv_comp _ hf hC.differentiableAt,fderiv_comp _ P.differentiableAt hC.differentiableAt,
    h₀,P.fderiv,fderiv_comp _ hF.differentiableAt hp.differentiableAt] at hd
  have hf' : DifferentiableAt ℂ D.marking (C 0) := by rw [h₀]; exact hφ.differentiableAt
  have hD := (hf'.hasFDerivAt.comp _ hC.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_const (1 : Mat r) (0 : Vec k)).congr_of_eventuallyEq hEq)
  rw [h₀] at hD
  ext i j
  obtain ⟨v,hv',_⟩ := hW.lifts j
  change (D.connectionRows (D.graph (y a))).mulVec (W.col j) i = 0
  have hzero : fderiv ℂ D.marking (D.graph (y a)) (fderiv ℂ C 0 v) = 0 := DFunLike.congr_fun hD v
  have h := hv _ (DFunLike.congr_fun hd v)
  change framePack r (_ * fderiv ℂ D.marking (D.graph (y a)) (fderiv ℂ C 0 v)) = _ at h
  rw [hzero,mul_zero,map_zero] at h
  rw [hv']
  exact congrFun h.symm i

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
