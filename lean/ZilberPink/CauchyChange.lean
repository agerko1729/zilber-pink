import ZilberPink.CauchyLocalSection
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic coefficient changes act by their values at the center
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

variable {κ : Type} [Fintype κ] (c : κ → ℂ → ℂ) (g : κ → Test plane ι)

private theorem slope_analytic {b : ℂ → ℂ} (hb : AnalyticAt ℂ b x) :
    AnalyticAt ℂ (dslope b x) x := by
  let U := {z | AnalyticAt ℂ b z}
  have hu : U ∈ 𝓝 x := hb.eventually_analyticAt
  exact ((Complex.differentiableOn_dslope hu).mpr (fun _ h => h.differentiableAt.differentiableWithinAt)).analyticAt hu

theorem Current.change (hc : ∀ j, AnalyticAt ℂ (c j) x) (hf : Clear (op C f) x)
    (hg : ∀ j, Clear (op C (g j)) x)
    (he : ∀ i, ∀ᶠ z in 𝓝 x, (f i).val z = ∑ j, c j z * (g j i).val z) :
    T.read f x = ∑ j, c j x * T.read (g j) x := by
  let b := f - ∑ j, c j x • g j
  have h (i) : ∃ q : Scalar, times (coord_field plane x) q = b i := by
    let u (z : ℂ) := ∑ j, dslope (c j) x z * (g j i).val z
    have hu : ∀ᶠ z in 𝓝 x, smooth u z := by
      filter_upwards [eventually_all.mpr (fun j => (slope_analytic (hc j)).eventually_analyticAt)] with z ht
      exact ContDiffAt.sum fun j _ => (smooth_analytic (ht j)).mul ((g j i).property.1 z)
    apply divisible hu

    filter_upwards [he i] with z hz
    simp only [b,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,Submodule.coe_sub,Submodule.coe_sum,
      Submodule.coe_smul,smul_eq_mul,hz,u,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_mul,← sub_smul_dslope (c j) x z,smul_eq_mul,mul_assoc]
  choose q hq using h
  exact T.linear_mod hf g hg _ q (sub_eq_iff_eq_add'.mp (funext fun i => (hq i).symm))

end CauchySystem
end
end ZilberPink.RiemannCover
