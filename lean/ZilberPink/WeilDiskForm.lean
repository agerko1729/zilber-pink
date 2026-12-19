import ZilberPink.ACIComparison
import ZilberPink.YHCovariant

/-!
# Real analyticity and reality of the Weil metric

A holomorphic frame of the filtration suffices even when the
splitting frame itself is discontinuous.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {R δ : ℝ}

open PuncturedLine
open scoped Matrix.Norms.Elementwise ComplexOrder

theorem analyticAt_weil {x : ℂ} (h : ∀ᶠ t in 𝓝 x, HorizontalAt w a Q H t) :
    AnalyticAt ℝ (fun z => weilForm w a Q (H z)) x := by
  obtain ⟨_,F,hf⟩ := h.self_of_nhds
  have ht := (hf.eventually_torusOperator_analyticAt
    (((tendsto_center x).eventually h).mono fun _ ht => ht.1)).self_of_nhds
  have ha (i j : Fin r) : AnalyticAt ℝ (fun z => torusOperator w a (H z) Complex.I i j) x := by
    have hh := (ht Complex.I i j).comp_of_eq ((analytic_offset x).restrictScalars (𝕜 := ℝ)) (offset_self x)
    simpa only [Function.comp_def,center_offset] using hh
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  unfold weilForm
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.fun_mul (ha k j)

theorem weil_im_zero {B : Mat r} (hB : Polarized w a Q B) (i j : Fin r) :
    (weilForm w a Q B i j).im = 0 := by
  have ht (k : Fin r) : (torusOperator w a B Complex.I k j).im = 0 :=
    Complex.conj_eq_iff_im.mp (congrFun (congrFun (torusOperator_conj hB Complex.I) k) j)
  simp [weilForm,Matrix.mul_apply,Complex.mul_im,ht]

theorem sq_re_im {B : Mat r} (hB : Polarized w a Q B) (v : Vec r) :
    sq w a Q B v = sq w a Q B (fun i => (v i).re) + sq w a Q B (fun i => (v i).im) := by
  simp only [sq,MetricCompact.quadratic,mulVec,dotProduct,Finset.mul_sum,Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re,Complex.mul_im,Pi.star_apply,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,weil_im_zero hB]
  ring

end ZilberPink.Coordinates.DiskMetric
