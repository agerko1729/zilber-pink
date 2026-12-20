import ZilberPink.BBTIndexTarget

/-!
# A tuple of regular scalar functions is regular in the affine chart
-/

namespace ZilberPink.Coordinates.PeriodAffine
open Set Function MvPolynomial
noncomputable section

variable {T : Type} [TopologicalSpace T] {d n : ℕ} {M : ProjectiveModel T n}

private theorem ratios {f : T → ℂ} (hf : M.RegularInCharts (AffineLine.model ∅)
    (fun x => AffineLine.of (f x) (by simp))) {j : Fin n} {x : T} (hx : M.rep x j ≠ 0) :
    ∃ (U : Set T) (p q : PrimeChart.Pol n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
      eval (M.chart j y) q ≠ 0 ∧ f y = eval (M.chart j y) p / eval (M.chart j y) q := by
  obtain ⟨U,i,P,D,hU,hu,h⟩ := hf.source_chart hx
  refine ⟨U,P 1 * D 0,D 1 * P 0,hU,hu,fun y hy => ?_⟩
  obtain ⟨_,hn,he⟩ := h y hy
  let v := (AffineLine.model ∅).rep (AffineLine.of (f y) (by simp)) i
  obtain ⟨hD,h₀⟩ := he 0
  obtain ⟨hD',h₁⟩ := he 1
  change 1 / v = _ at h₀
  change f y / v = _ at h₁
  have hp : eval (M.chart j y) (P 0) ≠ 0 := by
    intro h'
    rw [h',zero_div] at h₀
    exact div_ne_zero one_ne_zero hn h₀
  rw [map_mul,map_mul]
  refine ⟨mul_ne_zero hD' hp,?_⟩
  calc
    f y = (f y / v) / (1 / v) := by field_simp [show v ≠ 0 from hn]
    _ = _ := by rw [h₁,h₀];field_simp

theorem regular_tuple {f : T → Vec d}
    (hf : ∀ i, M.RegularInCharts (AffineLine.model ∅) (fun x => AffineLine.of (f x i) (by simp))) :
    M.RegularInCharts (model d) (into ∘ f) := by
  intro x
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  choose U p q ho hx he using fun i => ratios (hf i) hj
  refine ⟨{y | M.rep y j ≠ 0} ∩ ⋂ i,U i,j,0,Fin.cons 1 p,Fin.cons 1 q,
    (M.isOpen_chartDomain j).inter (isOpen_iInter_of_finite ho),⟨hj,mem_iInter.mpr hx⟩,
      fun y hy => ⟨hy.1,AffinePrincipal.nonzero _ _,?_⟩⟩
  rw [comp_apply,chart_into]
  refine Fin.cases (by simp) fun i => ?_
  simpa only [Fin.cons_succ] using he i y (mem_iInter.mp hy.2 i)

end
end ZilberPink.Coordinates.PeriodAffine
