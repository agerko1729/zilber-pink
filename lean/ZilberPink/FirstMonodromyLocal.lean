import ZilberPink.DiskFlowConst
import ZilberPink.InfinitesimalOrders

/-! The first variation of a fundamental matrix is a solution of the
infinitesimal gauge equation times that fundamental matrix. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Matrix Metric
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A B U V F G : ℂ → Mat r} {x : ℂ}

def LinearAt (A U : ℂ → Mat r) (x : ℂ) := HasDerivAt U (A x * U x) x

def JetAt (A B : ℂ → Mat r) (p : ℂ → Mat r × Mat r) (x : ℂ) :=
  Fundamental A (fun z => (p z).1) x ∧
    HasDerivAt (fun z => (p z).2) (A x * (p x).2 + B x * (p x).1) x

theorem SolvesAt.jet (h : SolvesAt A B F x) (hu : Fundamental A U x) :
    JetAt A B (fun z => (U z,F z * U z)) x := by
  refine ⟨hu,(h.fun_mul hu.2).congr_deriv ?_⟩
  simp only [add_mul,sub_mul,mul_assoc]
  abel

theorem JetAt.solves {p : ℂ → Mat r × Mat r} (h : JetAt A B p x) :
    SolvesAt A B (fun z => (p z).2 * ((p z).1)⁻¹) x := by
  apply (h.2.fun_mul (inverse_derivative h.1.2 h.1.1)).congr_deriv
  simp only [add_mul,neg_mul,mul_neg,mul_assoc,((p x).1).mul_nonsing_inv (isUnit_iff_ne_zero.mpr h.1.1),mul_one]
  abel

theorem linear_eq_germ (ha : AnalyticAt ℂ A x) (hf : ∀ᶠ z in 𝓝 x, LinearAt A F z)
    (hg : ∀ᶠ z in 𝓝 x, LinearAt A G z) (he : F x = G x) : F =ᶠ[𝓝 x] G := by
  obtain ⟨U,_,hu⟩ := exists_fundamental ha
  have hc : ∀ᶠ t in 𝓝 x, Fundamental (fun _ => 0) (fun _ => (1:Mat r)) t :=
    Eventually.of_forall fun t => ⟨by simp,by simpa using hasDerivAt_const t (1:Mat r)⟩
  have h (H) (hh : ∀ᶠ t in 𝓝 x, LinearAt A H t) :
      H =ᶠ[𝓝 x] connect (fun _ => 1) U ((U x)⁻¹ * H x * 1) :=
    connected_germ hc hu (by simpa only [LinearAt,Between,mul_zero,sub_zero] using hh)
  have hm := h F hf
  rw [he] at hm
  exact hm.trans (h G hg).symm

theorem solution_eq_germ (ha : AnalyticAt ℂ A x) (hf : ∀ᶠ z in 𝓝 x, SolvesAt A B F z)
    (hg : ∀ᶠ z in 𝓝 x, SolvesAt A B G z) (he : F x = G x) : F =ᶠ[𝓝 x] G := by
  obtain ⟨U,_,hu⟩ := exists_fundamental ha
  let H := fun z => F z - G z
  have h : ∀ᶠ z in 𝓝 x, Between A A H z := by
    filter_upwards [hf,hg] with z h₁ h₂
    apply (h₁.sub h₂).congr_deriv
    simp only [H,mul_sub,sub_mul]
    abel
  have ht := connected_germ hu hu h
  rw [show H x = 0 from sub_eq_zero.mpr he,mul_zero,zero_mul] at ht
  filter_upwards [ht] with t ht
  exact sub_eq_zero.mp (by simpa only [H,connect,mul_zero,zero_mul] using ht)

theorem exists_normalized (ha : AnalyticAt ℂ A x) (hb : AnalyticAt ℂ B x) :
    ∃ U F, U x = 1 ∧ F x = 0 ∧ ∀ᶠ t in 𝓝 x, Fundamental A U t ∧ SolvesAt A B F t := by
  obtain ⟨U,h₀,hu⟩ := exists_fundamental ha
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp (hu.and hb.eventually_analyticAt)
  let C := fun t => (U t)⁻¹ * B t * U t
  have hc : DifferentiableOn ℂ C (ball x s) := by
    intro t ht
    obtain ⟨⟨hd,hk⟩,hB⟩ := h ht
    exact (((inverse_derivative hk hd).differentiableAt.mul hB.differentiableAt).mul hk.differentiableAt).differentiableWithinAt
  obtain ⟨G,hG⟩ := hc.isExactOn_ball
  let V := fun t => U t * (G t - G x)
  refine ⟨U,fun t => V t * (U t)⁻¹,h₀,by simp [V],?_⟩
  filter_upwards [ball_mem_nhds x hs] with t ht
  have hv := (h ht).1
  have hj : JetAt A B (fun z => (U z,V z)) t := by
    refine ⟨hv,(hv.2.fun_mul ((hG t ht).sub_const (G x))).congr_deriv ?_⟩
    simp only [V,C,mul_assoc,(U t).mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hv.1)]
  exact ⟨hv,hj.solves⟩

end
end ZilberPink.Fuchsian.Infinitesimal
