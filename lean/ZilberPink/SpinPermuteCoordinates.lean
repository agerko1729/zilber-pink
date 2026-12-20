import ZilberPink.AffinePowerCoordinates
import ZilberPink.ChartSpecialization
import ZilberPink.GermAnalytic

/-! Classical neighborhoods and arithmetic specialization in affine coordinates. -/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)

theorem cons_vec (x : part p) : Fin.cons 1 (vec p x) = (model p).chart 0 x := by
  simpa only [vec,into_back] using (chart_into p (back p x)).symm

theorem analytic_cons (x : Vec d) : AnalyticAt ℂ (fun y : Vec d => (Fin.cons 1 y : Vec (d+1))) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  cases i using Fin.cases
  · exact analyticAt_const
  exact analyticAt_pi_iff.mp analyticAt_id _

theorem germ_vec (x : part p) : (model p).GermAnalytic (vec p) x :=
  (ProjectiveModel.germAnalytic_chart (nonzero p x)).comp (a:=Fin.tail)
    (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id i.succ)

theorem to_vec {x : part p} {P : part p → Prop} (h : (model p).Near x P) :
    ∀ᶠ y in 𝓝 (vec p x), ∃ z, vec p z = y ∧ P z := by
  obtain ⟨U,hU,hu⟩ := h.in_chart (nonzero p x)
  have ht := (analytic_cons (vec p x)).continuousAt.tendsto
  rw [cons_vec] at ht
  have hv : ∀ᶠ y in 𝓝 (vec p x), y ∈ region p := p.continuous_eval.continuousAt.eventually_ne (back p x).property
  filter_upwards [ht.eventually hU,hv] with y hy hv
  let v : region p := ⟨y,hv⟩
  exact ⟨into p v,congrArg Subtype.val (back_into p v),hu _ (nonzero p _) (by rwa [chart_into])⟩

theorem of_vec {x : part p} {P : Vec d → Prop} (h : ∀ᶠ y in 𝓝 (vec p x), P y) :
    (model p).Near x (fun y => P (vec p y)) :=
  ((model p).eventually_point_iff x _).mp ((germ_vec x).continuousAt.eventually h)

theorem germ_formula {x : part p} {f : part p → ℂ} (h : (model p).GermAnalytic f x) :
    ∃ g : Vec d → ℂ, AnalyticAt ℂ g (vec p x) ∧ (model p).Near x (fun y => f y = g (vec p y)) := by
  obtain ⟨l,hl,g,hg,he⟩ := h
  let A := fun v : Vec (d+1) => fun i => v i / v l
  have ha (i) : AnalyticAt ℂ (fun v : Vec (d+1) => v i) ((model p).chart 0 x) :=
    analyticAt_pi_iff.mp analyticAt_id i
  have hA : AnalyticAt ℂ A ((model p).chart 0 x) :=
    analyticAt_pi_iff.mpr fun i => (ha i).div (ha l) (div_ne_zero hl (nonzero p x))
  have hz (y : part p) : A (Fin.cons 1 (vec p y)) = (model p).chart l y := by
    rw [cons_vec]
    exact funext fun _ => div_div_div_cancel_right₀ (nonzero p y) _ _
  refine ⟨fun v => g (A (Fin.cons 1 v)),hg.comp_of_eq (hA.comp_of_eq (analytic_cons _) (cons_vec x)) (hz x),?_⟩
  exact he.mono fun y hy => hy.trans (congrArg g (hz y)).symm

theorem specializes_vec {x y : part p} (h : y ∈ (model p).arithmeticClosure {x}) :
    Specialization.Specializes (vec p x) (vec p y) := by
  have he := ((model p).mem_arithmeticClosure_iff_chart (nonzero p x) (nonzero p y)).mp h
  intro q hq
  specialize he (MvPolynomial.rename Fin.succ q)
  simp only [MvPolynomial.eval₂_rename] at he
  exact he hq

end
end ZilberPink.Coordinates.ScalarIncidence
