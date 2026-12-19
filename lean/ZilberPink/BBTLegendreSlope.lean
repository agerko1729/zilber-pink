import ZilberPink.UpperChartsLegendre
import ZilberPink.UpperChartsPolarized
import ZilberPink.IntegralFlags

/-!
# Upper half-plane coordinates for polarized rank-two flags
-/

namespace ZilberPink.Coordinates.UpperCharts

open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

abbrev Flags := polarizedFrames 1 label form

/-- A filtration frame need not split the Hodge decomposition. -/
def slope (B : Mat 2) : ℂ := B 0 0 / B 1 0

@[simp] theorem slope_frame (τ β : ℂ) : slope (frame τ β) = τ := by simp [slope,frame]

theorem upper_column {B : Mat 2} (hB : B ∈ Flags) : B 1 0 ≠ 0 ∧ 0 < (slope B).im := by
  obtain ⟨hd,H,hH,he⟩ := hB
  let v := fun i => B i 0
  have hn : v ≠ 0 := by
    intro h
    have h₀ : B 0 0 = 0 := congrFun h 0
    have h₁ : B 1 0 = 0 := congrFun h 1
    exact hd (by simp [Matrix.det_fin_two,h₀,h₁])
  have hv : v ∈ step label B 1 := by
    refine ⟨![1,0],?_,?_⟩
    · intro i hi
      fin_cases i <;> simp [label] at hi ⊢
    · funext i
      simp [v,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have hm : {i | 1 ≤ label i} = {i | label i = 1} := by ext i; fin_cases i <;> simp [label]
  rw [he,step,hm] at hv
  have h := hH.positive 1 v hv hn
  rw [alternating] at h
  norm_num [v,Complex.star_def,Pi.star_apply,Complex.mul_re,Complex.mul_im] at h
  have hb : B 1 0 ≠ 0 := by intro hz; simp [hz] at h
  refine ⟨hb,?_⟩
  rw [slope,Complex.div_im,← sub_div]
  exact div_pos (by linarith only [h]) (Complex.normSq_pos.mpr hb)

theorem steps_iff_slope {B C : Mat 2} (hB : B ∈ Flags) (hC : C ∈ Flags) :
    (∀ p, step label B p = step label C p) ↔ slope B = slope C := by
  have hb := step_one_frame hB.1 (show B 0 0 = slope B * B 1 0 from
    (div_mul_cancel₀ _ (upper_column hB).1).symm)
  have hc := step_one_frame hC.1 (show C 0 0 = slope C * C 1 0 from
    (div_mul_cancel₀ _ (upper_column hC).1).symm)
  constructor
  · intro he
    have hv := (hb ![slope B,1]).mpr (by simp)
    rw [he] at hv
    simpa using (hc _).mp hv
  intro he
  exact same_steps hB.1 hC.1 (Set.ext fun v => by rw [hb,hc,he])

theorem analytic_slope {B : Mat 2} (hB : B ∈ Flags) : AnalyticAt ℂ slope B := by
  have ha (i j : Fin 2) : AnalyticAt ℂ (fun A : Mat 2 => A i j) B :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt B
  exact (ha 0 0).div (ha 1 0) (upper_column hB).1

theorem frame_flag {τ : ℂ} (hτ : 0 < τ.im) : frame τ 0 ∈ Flags := by
  have hd : (frame τ 0).det ≠ 0 := by rw [det_frame,sub_zero]; intro h; simp [h] at hτ
  refine ⟨hd,splitting τ,polarized hτ,same_steps hd (polarized hτ).basis ?_⟩
  ext v
  rw [step_one,splitting,step_one]

theorem analytic_flag (τ : ℂ) : AnalyticAt ℂ (fun t => frame t 0) τ := by
  refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
  fin_cases i <;> fin_cases j <;> first | exact analyticAt_id | exact analyticAt_const

end
end ZilberPink.Coordinates.UpperCharts
