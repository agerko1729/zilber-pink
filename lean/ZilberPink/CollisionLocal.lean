import ZilberPink.CollisionChart
import ZilberPink.CollisionPower

/-!
# Normalizing a family of hyperplane tests

The common scalar between two Plücker representatives
cancels with its squared length in the real weight.
-/

namespace ZilberPink.Coordinates.WeightedDisk

open Filter
open scoped Topology

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I]
    {v : E → I → ℂ} {D : E → ℝ} {x : E}

def Presented (v : E → I → ℂ) (D : E → ℝ) (x : E) : Prop :=
  ∃ (f : E → I → ℂ) (A : E → ℝ), AnalyticAt ℂ f x ∧ ContinuousAt A x ∧ 0 < A x ∧
    ∀ᶠ y in 𝓝 x, ∃ c : ℂ, c ≠ 0 ∧ v y = c • f y ∧ D y = ‖c‖^2 * A y

theorem Presented.analytic_ratio (h : Presented v D x) (i j : I) (hj : v x j ≠ 0) :
    AnalyticAt ℂ (fun y => v y i / v y j) x := by
  obtain ⟨f,A,hf,_,_,hv⟩ := h
  have hn : f x j ≠ 0 := by
    obtain ⟨c,_,hc,_⟩ := hv.self_of_nhds
    intro hz
    apply hj
    simp [hc,hz]
  refine ((analyticAt_pi_iff.mp hf i).div (analyticAt_pi_iff.mp hf j) hn).congr ?_
  filter_upwards [hv] with y hy
  obtain ⟨c,hc,hf,_⟩ := hy
  simp only [hf,Pi.div_apply,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]

theorem Presented.continuous {b : E} {p : (ℂ × E) × ℂ}
    (h : Presented v D (p.1.2 + p.2 • b)) (i j : I) :
    ContinuousAt (relativeTest v D b i j) p := by
  obtain ⟨f,A,hf,hA,hp,hv⟩ := h
  let u := fun z : (ℂ × E) × ℂ => z.1.2 + z.2 • b
  have hu : ContinuousAt u p := by unfold u; fun_prop
  have hf' (i : I) : ContinuousAt (fun z => f (u z) i) p :=
    (analyticAt_pi_iff.mp hf i).continuousAt.comp_of_eq hu rfl
  have hc : ContinuousAt (relativeTest f A b i j) p :=
    (((hf' i).sub ((continuousAt_fst.fst).mul (hf' j))).norm.pow 2).div (hA.comp_of_eq hu rfl) hp.ne'
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually hv] with z hz
  obtain ⟨c,hc,hf,hD⟩ := hz
  change ‖v (u z) i - z.1.1 * v (u z) j‖^2 / D (u z) = _
  rw [hf,hD]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm z.1.1,← mul_sub,norm_mul,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]
  rfl

end ZilberPink.Coordinates.WeightedDisk
