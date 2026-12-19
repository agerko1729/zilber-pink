import ZilberPink.AAKHorizontal
import ZilberPink.ZOPatch
import ZilberPink.LowFlagSystems

/-!
# Adjoining flag coordinates to the comparison graph

The additional entries are the relative flag frame. The projection
onto the original coordinates forgets these entries.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

def extendFrame (w : Vec ν) : Vec (ν+r*r) :=
  FrameTuple.pack w ((D.marking w)⁻¹ * D.S (L.q (FrameTuple.base n r w)))

def flagGraph : X → Vec (ν+r*r) := D.extendFrame ∘ D.graph

def flagIndices (n r : ℕ) : Fin n ↪ Fin ((n+r*r)+r*r) :=
  (Fin.castAddEmb (r*r)).trans (Fin.castAddEmb (r*r))

def flagProjection (n r : ℕ) : Matrix (Fin n) (Fin ((n+r*r)+r*r)) ℂ :=
  FrameTuple.baseMatrix n r * FrameTuple.baseMatrix (n+r*r) r

theorem mulVec_flagProjection (w : Vec (ν+r*r)) :
    (flagProjection n r).mulVec w = w ∘ flagIndices n r := by
  rw [flagProjection,← Matrix.mulVec_mulVec,FrameTuple.mulVec_baseMatrix,FrameTuple.mulVec_baseMatrix]
  rfl

def flagVariables (n r : ℕ) : Fin r × Fin r → MvPolynomial (Fin ((n+r*r)+r*r)) ℤ :=
  fun ij => MvPolynomial.X (Fin.natAdd (n+r*r) (finProdFinEquiv ij))

theorem frameValue_flagVariables (w : Vec (ν+r*r)) :
    frameValue (flagVariables n r) w = FrameTuple.matrix ν r w := by
  ext i j
  exact eval₂_X _ _ _

@[simp] theorem base_extendFrame (w : Vec ν) : FrameTuple.base ν r (D.extendFrame w) = w :=
  FrameTuple.base_pack _ _

theorem flagGraph_coords (y : X) : D.flagGraph y ∘ flagIndices n r = M.chart L.j y := by
  change FrameTuple.base n r (FrameTuple.base ν r (D.extendFrame (D.graph y))) = _
  rw [base_extendFrame,graph,lift,FrameTuple.base_pack]

theorem extendFrame_analytic : AnalyticAt ℂ D.extendFrame (D.graph x) := by
  let w := M.chart L.j x
  have h : D.Shift (L.q w) := L.origin.symm ▸ D.eventually_shift.self_of_nhds
  let F := D.frameChart h L.analytic
  have hq : AnalyticAt ℂ (L.q ∘ FrameTuple.base n r) (D.graph x) :=
    L.analytic.comp_of_eq (FrameTuple.analytic_base n r _) (FrameTuple.base_pack _ _)
  have h₀ : (L.q ∘ FrameTuple.base n r) (D.graph x) = 0 := by
    simp only [Function.comp_apply,graph,lift,FrameTuple.base_pack,L.origin]
  have he : F.θ = D.marking := D.marking_eq _ _
  have hm := F.marking
  have hi := F.θ₀
  rw [he] at hm hi
  let a := D.graph x
  let T := fun v => D.marking (a + v)
  have ht (i j) : AnalyticAt ℂ (fun v => T v i j) 0 :=
    (hm i j).comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero a)
  have hT : (T 0).det ≠ 0 := by
    rw [show T 0 = D.marking (D.lift w) by simp [T,a,graph,w],hi,Matrix.det_one]
    exact one_ne_zero
  have hj (i j) : AnalyticAt ℂ (fun v => (D.marking v)⁻¹ i j) a := by
    have hc : AnalyticAt ℂ (fun v : Vec ν => v - a) a := analyticAt_id.fun_sub analyticAt_const
    simpa only [Function.comp_def,T,add_sub_cancel] using
      (analytic_inverse_frame ht hT i j).comp_of_eq hc (sub_self a)
  apply FrameTuple.analytic_pack analyticAt_id
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    (hj i k).fun_mul ((D.frame.analytic k j).comp_of_eq hq h₀)

theorem flagGraph_analytic : M.GermAnalytic D.flagGraph x :=
  D.germAnalytic_graph.comp D.extendFrame_analytic

theorem near_flagGraph : M.Near x (fun y =>
    y ∈ V.patch D.i ∧ (FrameTuple.matrix ν r (D.flagGraph y)).det ≠ 0 ∧
    ∀ p, step V.label (FrameTuple.matrix ν r (D.flagGraph y)) p = step V.label (V.H D.i y) p) := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have ht : Tendsto (L.q ∘ M.chart L.j ∘ M.value) (𝓝 (M.point x)) (𝓝 0) :=
    L.origin ▸ L.analytic.continuousAt.tendsto.comp (M.continuousAt_chart hj).tendsto
  have hs : M.Near x (fun y => D.Shift (L.q (M.chart L.j y))) :=
    (M.eventually_point_iff x _).mp (ht.eventually D.eventually_shift)
  refine (hs.and L.recovers).mono fun y ⟨hs,h⟩ => ?_
  have he := (h (Set.mem_univ _)).2
  have hg : D.marking (D.graph y) = 1 := by
    simp only [marking,graph,lift,FrameTuple.base_pack,FrameTuple.matrix_pack]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs.invertible)
  rw [flagGraph,Function.comp_apply,extendFrame,FrameTuple.matrix_pack,hg,inv_one,one_mul,
    graph,lift,FrameTuple.base_pack]
  exact ⟨he ▸ hs.mem,by simpa only [add_zero,he] using hs.frame.flags.self_of_nhds⟩

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
