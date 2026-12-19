import ZilberPink.AdherenceCurve

/-!
# Approaching maps from regular families in an affine chart
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open MvPolynomial
variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    {j : Fin B.n} (hj : ∀ x, B.M.rep (f x) j ≠ 0)

include hf hj in
private theorem coordinate_regular (l : Fin B.n) :
    A.M.RegularInCharts (AffineLine.model ∅) (fun u => AffineLine.of (B.M.chart j (f u) l) (by simp)) := by
  intro x
  obtain ⟨V,i,k,P,D,ho,hx,he⟩ := hf x
  refine ⟨V,i,0,![1,P l * D j],![1,D l * P j],ho,hx,?_⟩
  intro u hu
  obtain ⟨hi,hk,h⟩ := he u hu
  have hn : B.M.chart k (f u) j ≠ 0 := div_ne_zero (hj u) hk
  have hp : MvPolynomial.eval (A.M.chart i u) (P j) ≠ 0 := fun h' => hn (by rw [(h j).2,h',zero_div])
  refine ⟨hi,one_ne_zero,?_⟩
  intro a
  fin_cases a
  · simp
  simp [AffineLine.chart_zero]
  refine ⟨⟨(h l).1,hp⟩,?_⟩
  have eqn : B.M.chart j (f u) l = B.M.chart k (f u) l / B.M.chart k (f u) j := by
    unfold ProjectiveModel.chart
    field_simp
  rw [eqn,(h l).2,(h j).2]
  field_simp [(h j).1,(h l).1]

include hf hj in
theorem ApproachingMap.of_regular (hn : ∃ x y, f x ≠ f y) :
    ∃ L : ApproachingMap B.n, ∃ e : A.M.Points ≃ₜ L.A.M.Points,
      ∀ t, L.f (e t) = B.M.chart j (f (A.M.value t)) := by
  let F := fun u => B.M.chart j (f (A.M.value u))
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (B.M.continuousAt_chart (hj (A.M.value u))).comp_of_eq hf.onPoints.continuous.continuousAt rfl
  obtain ⟨x,y,hn⟩ := hn
  have h : ∃ k, B.M.chart j (f x) k ≠ B.M.chart j (f y) k := by
    by_contra! he
    exact hn (B.M.eq_of_chart_eq (hj x) (hj y) (funext he))
  obtain ⟨k,hk⟩ := h
  exact ⟨⟨A,⟨F,hc⟩,k,_,coordinate_regular hf hj k,fun _ => rfl,⟨A.M.point x,A.M.point y,hk⟩⟩,
    Homeomorph.refl _,fun _ => rfl⟩

end
end ZilberPink.ComplexGerms
