import ZilberPink.IsogenyHeightCost

/-! # Cost of a pair of arithmetic parameters in the Segre model -/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Precision AffineLine PeriodSquare
variable {b c : ℕ}

theorem Cost.chart {x : Space twice} (h : Cost (coord x) b) : Locus.ArithmeticCost (L.chart 0 x) b b := by
  obtain ⟨E,hE,hg,hm,hd,h⟩ := h
  rw [show L.chart 0 x = ![1,coord x] from chart_zero x]
  refine ⟨E,hE,hg,?_,hd,?_⟩
  · intro i
    fin_cases i
    · exact E.one_mem
    exact hm 0
  intro F hF he v hv i
  letI := hF
  fin_cases i
  · change HeightLE (v 0) b
    rw [show v 0 = 1 from Subtype.ext (congrFun hv 0)]
    exact HeightLE.one _
  exact h F he (fun _ => v 1) (funext fun _ => congrFun hv 1) 0

theorem tensor_cost {n m : ℕ} {x : Vec n} {y : Vec m}
    (hx : Locus.ArithmeticCost x b b) (hy : Locus.ArithmeticCost y c c) :
    Locus.ArithmeticCost (Segre.tensor x y) (b*c) (b+c) := by
  obtain ⟨E,hE,hg,hm,hd,h⟩ := hx
  obtain ⟨F,hF,_,hn,hf,h'⟩ := hy
  letI := hE
  letI := hF
  let A := E ⊔ F
  letI : NumberField A := NumberField.of_module_finite ℚ _
  refine ⟨A,inferInstance,hg.trans le_sup_left,?_,(IntermediateField.finrank_sup_le E F).trans
    (Nat.mul_le_mul hd hf),?_⟩
  · intro i
    exact A.mul_mem ((show E ≤ A from le_sup_left) (hm _)) ((show F ≤ A from le_sup_right) (hn _))
  intro K hK he v hv i
  letI := hK
  have he' : E ≤ K := le_sup_left.trans he
  have hf' : F ≤ K := le_sup_right.trans he
  let X := fun j => (⟨x j,he' (hm j)⟩ : K)
  let Y := fun j => (⟨y j,hf' (hn j)⟩ : K)
  rw [show v i = X (finProdFinEquiv.symm i).1 * Y (finProdFinEquiv.symm i).2 from Subtype.ext (congrFun hv i)]
  exact (h K he' X rfl _).mul (h' K hf' Y rfl _)

theorem square_cost (hb : 2 ≤ b) (x : Plane) (hx : Cost (coord x.fst) b) (hy : Cost (coord x.snd) b) :
    Chow.DefinedOverAlgebraics M.chow {x} ∧ pointBudget M x ≤ b^4 := by
  have hp : M.rep x (Segre.index 0 0) ≠ 0 := (L.segre_nonzero_iff L).mpr ⟨by simp [L],by simp [L]⟩
  have hc : Locus.ArithmeticCost (M.chart (Segre.index 0 0) x) (b*b) (b+b) := by
    rw [show M.chart _ x = _ from L.segre_chart L x 0 0]
    exact tensor_cost hx.chart hy.chart
  have hh := M.point_chartBounded_of_cost hp hc
  have he := stable_plane.defined_of_chartBounded hh
  have hk := (M.chartCost_le_iff he _).mpr hh
  refine ⟨he,?_⟩
  unfold pointBudget
  have h₂ : 4 ≤ b^2 := by nlinarith
  nlinarith only [hk,hb,h₂,Nat.mul_le_mul_left (b^2) h₂]

end
end ZilberPink.Legendre.IsogenyHeight
