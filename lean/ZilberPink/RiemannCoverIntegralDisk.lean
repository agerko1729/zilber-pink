import ZilberPink.RiemannCoverDisk

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

namespace Spot
open Metric

variable [T2Space Ω] {x : Ω} (D : Spot A x)

theorem test_nonpos (y : Ω) : (D.test y).re ≤ 0 := by
  by_cases hz : y ∉ D.set ∨ A.proj y = A.proj x
  · simp [D.test_zero hz]
  push Not at hz
  rw [D.test_eq (D.region hz.1) hz.2,Complex.ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (cut_nonpos _)

omit [T2Space Ω] in
theorem test_neg : ∃ y, (D.test y).re < 0 := by
  obtain ⟨t,ht,hc⟩ := cut_neg
  let s := D.radius * Real.sqrt t
  have hs : 0 < s := mul_pos D.pos (Real.sqrt_pos.mpr ht.1)
  have hs' : s^2 = D.radius^2 * t := by rw [show s = _ from rfl,mul_pow,Real.sq_sqrt ht.1.le]
  have hl : s < D.radius := by
    apply (sq_lt_sq₀ hs.le D.pos.le).mp
    rw [hs']
    exact mul_lt_of_lt_one_right (sq_pos_of_pos D.pos) ht.2
  let z := A.proj x + (s : ℂ)
  have he : ‖z-A.proj x‖ = s := by simp [z,abs_of_pos hs]
  have hz : z ∈ D.chart.domain := D.incl (by rw [mem_closedBall,dist_eq_norm,he]; exact hl.le)
  have hh : z ≠ A.proj x := by intro h; rw [h,sub_self,norm_zero] at he; exact hs.ne' he.symm
  have ha : argument (A.proj x) D.radius z = t := by
    rw [argument,he,hs',inv_mul_cancel_left₀ (pow_ne_zero _ D.pos.ne')]
  refine ⟨D.chart.lift z,?_⟩
  rw [D.test_eq (D.chart.mem hz) (by rwa [D.chart.proj z hz]),Complex.ofReal_re,D.chart.proj z hz,ha]
  exact mul_neg_of_pos_of_neg (mul_pos two_pos (inv_pos.mpr (sq_pos_of_pos D.pos))) hc

theorem test_bound {M : ℝ} (hm : 0 ≤ M) (hb : ∀ t ∈ Icc (0:ℝ) 1, |deriv cut t| ≤ M) (y : Ω) :
    ‖D.test y‖ ≤ 2 * (D.radius^2)⁻¹ * M := by
  by_cases hz : y ∉ D.set ∨ A.proj y = A.proj x
  · rw [D.test_zero hz,norm_zero]; positivity
  push Not at hz
  have ht : argument (A.proj x) D.radius (A.proj y) ∈ Icc (0:ℝ) 1 := by
    refine ⟨by unfold argument; positivity,?_⟩
    rw [argument,← div_eq_inv_mul,div_le_one (sq_pos_of_pos D.pos)]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.dist_le hz.1) 2
  rw [D.test_eq (D.region hz.1) hz.2,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hb _ ht) (by positivity)

variable [MeasurableSpace Ω] [BorelSpace Ω]

theorem area : A.area.real D.set = D.radius^2 * Real.pi := by
  let B : Disk := ⟨A.proj x,D.radius,D.pos⟩
  have h : A.SectionOn B D.chart.lift := ⟨D.chart.cont,fun z hz => D.chart.proj z (D.incl hz)⟩
  have he := congrArg (fun μ : Measure Ω => μ univ) (h.map_area A.euclidean_area)
  dsimp only at he
  rw [Measure.map_apply D.chart.cont.measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,B.volume_region] at he
  change (A.area (D.chart.lift '' B.region)).toReal = B.area
  rw [← he,ENNReal.toReal_ofReal B.area_pos.le]

theorem openPos (A : PlaneAtlas Ω) : Measure.IsOpenPosMeasure A.area := by
  refine ⟨fun U hU ⟨y,hy⟩ hz => ?_⟩
  obtain ⟨D,hD⟩ := exists_small (A := A) (hU.mem_nhds hy)
  have h : A.area.real D.set = 0 := by simp [Measure.real,measure_mono_null hD hz]
  rw [D.area] at h
  exact (mul_pos (sq_pos_of_pos D.pos) Real.pi_pos).ne' h

theorem integral_test_ne : (∫ y, D.test y ∂A.area) ≠ 0 := by
  haveI := openPos A
  let L := -Complex.reCLM
  obtain ⟨y,hy⟩ := D.test_neg
  have h := integral_pos_of_integrable_nonneg_nonzero (x := y)
    (L.continuous.comp D.test_mem.1.continuous) (L.integrable_comp (integrable_test D.test_mem))
    (fun z => neg_nonneg.mpr (D.test_nonpos z)) (neg_pos.mpr hy).ne'
  intro he
  change 0 < ∫ z, L (D.test z) ∂A.area at h
  rw [L.integral_comp_comm (integrable_test D.test_mem),he,map_zero] at h
  exact lt_irrefl _ h

end Spot

end
end ZilberPink.RiemannCover
