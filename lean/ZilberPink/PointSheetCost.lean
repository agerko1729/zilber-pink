import ZilberPink.PointSheetDyadic
import ZilberPink.ZOLifts

/-!
# The chart cost of an arithmetic point
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

private theorem coordinate_test {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {d h : ℕ} (hd : Module.finrank ℚ K ≤ d) {v : K} (hv : HeightLE v h) (i : Fin n) :
    MvPolynomial.X i - C (σ v) ∈ tests (Fin n) (d+h+1) := by
  classical
  refine ⟨K,inferInstance,inferInstance,σ,MvPolynomial.X i - C v,by omega,?_,?_,by simp⟩
  · exact (totalDegree_sub _ _).trans (by simp)
  intro e
  have hX : HeightLE ((MvPolynomial.X i : MvPolynomial _ K).coeff e) 0 := by
    rw [coeff_X']
    split <;> first | exact HeightLE.one _ | exact HeightLE.zero _
  have hC : HeightLE ((C v : MvPolynomial _ K).coeff e) h := by
    rw [coeff_C]
    split <;> first | exact hv | exact HeightLE.zero _
  change HeightLE _ (d+h+1)
  rw [coeff_sub,sub_eq_add_neg]
  exact (hX.add hC.neg).mono (by omega)

theorem point_chartBounded_of_cost {d h : ℕ} {x : X} (hj : M.rep x j ≠ 0)
    (hc : Locus.ArithmeticCost (M.chart j x) d h) :
    M.pointsOf (fun _ => x) 0 ∈ M.chartBounded (d+h+1) := by
  classical
  obtain ⟨J,hJ,_,hv,hd,hh⟩ := hc
  letI := hJ
  let v := fun i => (⟨M.chart j x i,hv i⟩ : J)
  have he : algebraMap J ℂ ∘ v = M.chart j x := rfl
  let q := fun i => MvPolynomial.X i - C (M.chart j x i)
  let E := Finset.univ.image q
  refine ⟨j,E,⟨x,mem_singleton _,hj⟩,?_,?_,?_⟩
  · rintro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact coordinate_test (algebraMap J ℂ) hd (hh J le_rfl v he i) i
  · intro y hy _ p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    rw [show y = x from hy]
    simp [q]
  intro Y hY hlt
  apply hlt.not_ge
  apply M.subset_closed_of_near (M.pointsOf (fun _ => x) 0).isClosed (hlt.le (mem_singleton _))
  refine ⟨j,hj,Set.univ,univ_mem,fun y hy _ hm => ?_⟩
  apply eq_of_chart_eq hy hj
  funext i
  have hv := hY hm hy (q i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  simpa only [q,map_sub,eval_X,eval_C,sub_eq_zero] using hv

end
end ZilberPink.Coordinates.ProjectiveModel
