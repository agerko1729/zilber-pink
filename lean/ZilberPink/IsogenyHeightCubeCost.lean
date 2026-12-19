import ZilberPink.IsogenyHeightPairCost
import ZilberPink.ABZPowers

/-! # Cost of a repeated arithmetic pair on the third power -/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors AffineLine Precision ModelObj

def ChartCost {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) (x : X) (b : ℕ) : Prop :=
  ∃ j, M.rep x j ≠ 0 ∧ Locus.ArithmeticCost (M.chart j x) b b

theorem ChartCost.product {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {x : X} {y : Y} {b c : ℕ}
    (hx : ChartCost M x b) (hy : ChartCost N y c) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ChartCost (M.segre N) ⟨x,y⟩ (b*c) := by
  obtain ⟨i,hi,h⟩ := hx
  obtain ⟨j,hj,k⟩ := hy
  refine ⟨Segre.index i j,(M.segre_nonzero_iff N).mpr ⟨hi,hj⟩,?_⟩
  rw [M.segre_chart N]
  exact (tensor_cost h k).mono le_rfl (by nlinarith [Nat.mul_le_mul_left b hc,Nat.mul_le_mul_right c hb])

theorem Cost.origin_chart {x : ℂ} {b : ℕ} (h : Cost x b) (t : origin.X) : ChartCost origin.M t b := by
  let M : ProjectiveModel origin.X 1 := origin.M
  obtain ⟨i,hi⟩ := Segre.exists_nonzero (M.nonzero t)
  obtain ⟨E,hE,hg,_,hd,_⟩ := h
  have he (j : Fin 1) : M.chart i t j = 1 := by rw [Subsingleton.elim j i]; exact div_self hi
  refine ⟨i,hi,E,hE,hg,fun j => (he j).symm ▸ E.one_mem,hd,?_⟩
  intro K hK _ v hv j
  letI := hK
  rw [show v j = 1 from Subtype.ext ((congrFun hv j).trans (he j))]
  exact HeightLE.one b

abbrev cube := ModelObj.origin.power line 3

def triplePoint (x y : Space twice) : cube.X := ⟨⟨⟨Classical.arbitrary ModelObj.origin.X,x⟩,y⟩,x⟩

theorem cube_cost {b : ℕ} (hb : 2 ≤ b) {x y : Space twice} (hx : Cost (coord x) b) (hy : Cost (coord y) b) :
    Chow.DefinedOverAlgebraics cube.M.chow {triplePoint x y} ∧ pointBudget cube.M (triplePoint x y) ≤ b^7 := by
  have hk : ChartCost line.M x b := ⟨0,by simp [line],hx.chart⟩
  have hl : ChartCost line.M y b := ⟨0,by simp [line],hy.chart⟩
  have h₂ : 2 ≤ b*b := by nlinarith
  have h₃ : 2 ≤ b*b*b := h₂.trans (le_mul_of_one_le_right' (by omega))
  have ho := hx.origin_chart (Classical.arbitrary ModelObj.origin.X)
  have hc : ChartCost cube.M (triplePoint x y) (b^4) := by
    rw [show b^4 = b*b*b*b by ring]
    exact (((ho.product hk hb hb).product hl h₂ hb).product hk h₃ hb)
  obtain ⟨i,hi,hc⟩ := hc
  have ht := cube.M.point_chartBounded_of_cost hi hc
  have he := (ModelObj.origin.power_stable line origin_stable stable_line 3).defined_of_chartBounded ht
  have hg := (cube.M.chartCost_le_iff he _).mpr ht
  refine ⟨he,?_⟩
  have h₄ : 1 ≤ b^4 := one_le_pow₀ (by omega)
  rw [show b^7 = b^4 * b^3 by ring]
  exact (show pointBudget cube.M _ ≤ b^4 * 8 by unfold pointBudget; omega).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 3))

end
end ZilberPink.Legendre.IsogenyHeight
