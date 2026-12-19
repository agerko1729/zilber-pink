import ZilberPink.FAProjector
import ZilberPink.ShiftFrame

/-!
# Holomorphic sections of a moving filtration step

Use the moving columns above the cut and the central
columns below it to normalize a holomorphic section.
-/

namespace ZilberPink.Coordinates.FixedPart

open Set Matrix Filter SplitAnalytic FiniteMonodromy
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {p : ℤ} {a : Fin r → ℤ} {F H : Vec d → Mat r}

private theorem radial_deriv (v : Vec d) (z : ℂ) {c : Vec d → Vec r}
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) (z • v)) (hc : AnalyticAt ℂ c (z • v)) :
    deriv (fun b : ℂ => (F (b • v)).mulVec (c (b • v))) z =
      (tangent (fun t => F (z • v + t)) v).mulVec (c (z • v)) +
      (F (z • v)).mulVec (fun j => fderiv ℂ (fun t => c t j) (z • v) v) := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun b : ℂ => ∑ j, F (b • v) i j * c (b • v) j)
    ((∑ j, tangent (fun t => F (z • v + t)) v i j * c (z • v) j) +
      ∑ j, F (z • v) i j * fderiv ℂ (fun t => c t j) (z • v) v) z
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  have hl : HasDerivAt (fun b : ℂ => b • v) v z := by simpa using (hasDerivAt_id' z).smul_const v
  have hd := (hF i j).differentiableAt.hasFDerivAt.comp_hasDerivAt z hl
  have he := (analyticAt_pi_iff.mp hc j).differentiableAt.hasFDerivAt.comp_hasDerivAt z hl
  have ht : tangent (fun t => F (z • v + t)) v i j = fderiv ℂ (fun t => F t i j) (z • v) v := by
    unfold tangent
    rw [fderiv_comp_add_left (f := fun t => F t i j), add_zero]
  rw [ht]
  exact hd.mul he

private theorem horizontal_radial (hF : AnalyticAt ℂ F 0)
    (ht : ∀ᶠ t in 𝓝 0, HorizontalFrame a (fun u => H (t + u)) (fun u => F (t + u)))
    {c : Vec d → Vec r} (hc : AnalyticAt ℂ c 0) (hz : ∀ t j, ¬ p ≤ a j → c t j = 0) (v : Vec d) :
    ∀ᶠ z : ℂ in 𝓝 0, deriv (fun b : ℂ => (F (b • v)).mulVec (c (b • v))) z ∈
      step a (F (z • v)) (p - 1) := by
  have hl : Tendsto (fun z : ℂ => z • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => z • v) from continuous_id.smul continuous_const).tendsto 0
  filter_upwards [hl.eventually ht, hl.eventually hF.eventually_analyticAt, hl.eventually hc.eventually_analyticAt]
    with z ht hF hc
  have hd : (F (z • v)).det ≠ 0 := by simpa only [add_zero] using ht.flags.self_of_nhds.1
  rw [radial_deriv v z (fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF i)) hc]
  apply (mem_columns hd _ _).mpr
  intro i hi
  change ¬ p - 1 ≤ a i at hi
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    one_mulVec, Pi.add_apply]
  have hz' : (fun t => c t i) = fun _ => 0 := funext fun t => hz t i (by omega)
  simp only [hz', fderiv_const_apply, ContinuousLinearMap.zero_apply, add_zero]
  change (∑ j, ((F (z • v))⁻¹ * tangent (fun t => F (z • v + t)) v) i j * c (z • v) j) = 0
  apply Finset.sum_eq_zero
  intro j _
  change ((F (z • v))⁻¹ * tangent (fun t => F (z • v + t)) v) i j * c (z • v) j = 0
  by_cases hj : p ≤ a j
  · have he := ht.horizontal v j
    simp only [add_zero] at he
    have hh : ((F (z • v))⁻¹ * tangent (fun t => F (z • v + t)) v) i j = 0 :=
      (mem_columns hd _ _).mp he i (show ¬ a j - 1 ≤ a i by omega)
    rw [hh, zero_mul]
  rw [hz _ _ hj, mul_zero]

theorem exists_section (h : HorizontalFrame a H F) (h₀ : F 0 = H 0)
    (ht : ∀ᶠ t in 𝓝 0, HorizontalFrame a (fun u => H (t + u)) (fun u => F (t + u)))
    {v : Vec r} (hv : v ∈ step a (H 0) p) :
    ∃ f : Vec d → Vec r, AnalyticAt ℂ f 0 ∧ f 0 = v ∧
      (∀ᶠ t in 𝓝 0, f t ∈ step a (H t) p ∧ f t - f 0 ∈ columnSpace (H 0) {i | a i < p}) ∧
      ∀ b : Vec d, ∀ᶠ z : ℂ in 𝓝 0, deriv (fun s : ℂ => f (s • b)) z ∈ step a (F (z • b)) (p - 1) := by
  let B : Vec d → Mat r := fun t i j => if p ≤ a j then F t i j else F 0 i j
  have hB : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0 := by
    intro i j
    by_cases he : p ≤ a j
    · simpa only [B, if_pos he] using h.analytic i j
    simp only [B, if_neg he]
    exact analyticAt_const
  have hB₀ : B 0 = F 0 := by ext i j; simp [B]
  have hdet := h.flags.self_of_nhds.1
  have hd : (B 0).det ≠ 0 := hB₀.symm ▸ hdet
  let u := fun t => (B t)⁻¹.mulVec v
  let c := fun t j => if p ≤ a j then u t j else 0
  let f := fun t => (F t).mulVec (c t)
  have hc : AnalyticAt ℂ c 0 := by
    apply analyticAt_pi_iff.mpr
    intro j
    by_cases he : p ≤ a j
    · simp only [if_pos he]
      change AnalyticAt ℂ (fun t => ∑ k, (B t)⁻¹ j k * v k) 0
      exact Finset.analyticAt_fun_sum _ fun k _ => (analytic_inverse_frame hB hd j k).fun_mul analyticAt_const
    simp only [if_neg he]
    exact analyticAt_const
  have hcz (t) (j) (hj : ¬ p ≤ a j) : c t j = 0 := if_neg hj
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i =>
    show AnalyticAt ℂ (fun t => ∑ j, F t i j * c t j) 0 from
      Finset.analyticAt_fun_sum _ fun j _ => (h.analytic i j).fun_mul (analyticAt_pi_iff.mp hc j)
  have hcc : c 0 = (F 0)⁻¹.mulVec v := by
    funext j
    simp only [c, u, hB₀]
    split_ifs with he
    · rfl
    exact ((mem_columns hdet _ _).mp (h₀.symm ▸ hv) j he).symm
  have hf₀ : f 0 = v := by
    simp only [f, hcc, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have hF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (h.analytic i)
  refine ⟨f, hf, hf₀, ?_, horizontal_radial hF ht hc hcz⟩
  have hcont : ContinuousAt B 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hB i j).continuousAt
  filter_upwards [h.flags, (continuous_id.matrix_det.continuousAt.comp hcont).eventually_ne hd] with t ht hd'
  change (B t).det ≠ 0 at hd'
  refine ⟨(ht.2 p).subset ⟨c t, hcz t, rfl⟩, ?_⟩
  have he : (B t).mulVec (u t) = f 0 := by
    rw [hf₀, show u t = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd'), one_mulVec]
  rw [← he, ← h₀]
  refine ⟨c t - u t, ?_, ?_⟩
  · intro j hj
    simp only [Pi.sub_apply, c, if_pos (show p ≤ a j from le_of_not_gt hj), sub_self]
  funext i
  change (∑ j, F 0 i j * (c t j - u t j)) = (∑ j, F t i j * c t j) - ∑ j, B t i j * u t j
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : p ≤ a j <;> simp [B, c, hj]

end ZilberPink.Coordinates.FixedPart
