import ZilberPink.CauchyLocalSection

/-!
# Localizing a fundamental solution inside a disk
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] {C : Coeff plane ι} (T : Current C)
  {x : ℂ} {f g : Test plane ι}

theorem D_mul {u v : ℂ → ℂ} (hu : smooth u x) (hv : smooth v x) :
    D (u*v) x = D u x * v x + u x * D v x := by
  have hd := fderiv_mul (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))
  change fderiv ℝ (u*v) x 1 + Complex.I * fderiv ℝ (u*v) x Complex.I =
    (fderiv ℝ u x 1 + Complex.I * fderiv ℝ u x Complex.I) * v x +
    u x * (fderiv ℝ v x 1 + Complex.I * fderiv ℝ v x Complex.I)
  rw [hd]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

variable (B : Spot plane x) {u : Fields ι} (h : ∀ z ∈ B.set, Solves C u z)

def localized : Test plane ι := fun i =>
  ⟨B.bump * u i,cut_germ (u i) ⟨B.bump,B.selector.test⟩ (fun z hz => (h z (B.supported hz) i).1)⟩

theorem localized_rep : Represents (localized B h) u x := by
  intro i
  filter_upwards [B.selector.one] with z hz
  exact (congrArg (· * u i z) hz).trans (one_mul _)

theorem localized_op (i : ι) (z : ℂ) :
    (op C (localized B h) i).val z = D B.bump z * u i z := by
  rw [op_apply]
  change D (B.bump * u i) z - (∑ j, (C i j).val z * (B.bump z * u j z)) = _
  by_cases hz : z ∈ B.set
  · rw [D_mul (show smooth B.bump z from B.selector.test.1 z) (h z hz i).1,(h z hz i).2,Finset.mul_sum]
    simp only [mul_left_comm (B.bump z)]
    exact add_sub_cancel_right _ _
  have hb : B.bump =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hh => hz (B.supported hh))
  have hu : B.bump * u i =ᶠ[𝓝 z] 0 := hb.mono (fun y hy => mul_eq_zero_of_left hy _)
  simp only [D_eq hb,D_eq hu,hb.self_of_nhds,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,sub_zero,
    D_zero (show AnalyticAt ℂ (0 : ℂ → ℂ) z from analyticAt_const)]

theorem localized_kernel (hx : Clear (op C (localized B h)) x) (i : ι) (z : ℂ) :
    (kernelTest C (localized B h) x hx i).val z = B.test z * u i z := by
  change (op C (localized B h) i).val z / (z-x) = (D B.bump z / (z-x)) * u i z
  rw [localized_op]
  ring

end CauchySystem
end
end ZilberPink.RiemannCover
