import ZilberPink.LegendreExceptions
import ZilberPink.LegendreMatch

/-!
# A nonscalar rational fractional linear map fixing a quadratic period
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open UpperCharts

theorem fixed_matrix {s : ℂ} (hs : 0 < s.im) (h : QuadraticSlope s) :
    ∃ (a b : ℚ) (e : RationalChange 2),
      e.l = !![(a:ℂ),(b:ℂ);1,0] ∧ s^2 = (a:ℂ)*s + b := by
  obtain ⟨a,b,he⟩ := h
  let T : Matrix (Fin 2) (Fin 2) ℚ := !![a,b;1,0]
  have hb : b ≠ 0 := by
    intro h
    rw [h,Rat.cast_zero,add_zero] at he
    have hf : s*(s-a) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hf with h | h
    · simp [h] at hs
    · simp [sub_eq_zero.mp h] at hs
  have hd : IsUnit T.det := isUnit_iff_ne_zero.mpr (by simp [T,Matrix.det_fin_two,hb])
  let f := Rat.castHom ℂ
  have hu : T.map f * (T⁻¹).map f = 1 := by rw [← Matrix.map_mul,Matrix.mul_nonsing_inv _ hd]; simp
  let e : RationalChange 2 := ⟨T.map f,(T⁻¹).map f,hu,mul_eq_one_comm.mp hu,
    fun i j => ⟨T i j,rfl⟩,fun i j => ⟨(T⁻¹) i j,rfl⟩⟩
  refine ⟨a,b,e,?_,he⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e,T,f]

theorem not_fixed_near {s : ℂ → ℂ} (ha : AnalyticAt ℂ s 0) (hn : deriv s 0 ≠ 0)
    (hs : 0 < (s 0).im) (a b : ℚ) : ¬ (∀ᶠ t in 𝓝 0, (s t)^2 = (a:ℂ)*s t+b) := by
  intro h
  have he : (fun t => (s t)^2) =ᶠ[𝓝 0] (fun t => (a:ℂ)*s t+b) := h
  have hd := ha.differentiableAt.hasDerivAt
  have hh := ((hd.pow 2).deriv.symm.trans he.deriv_eq).trans ((hd.const_mul (a:ℂ)).add_const (b:ℂ)).deriv
  have hz : 2*s 0 = a := by
    apply mul_right_cancel₀ hn
    simpa using hh
  have ht := congrArg Complex.im hz
  norm_num at ht
  linarith

end PeriodSquare
end
end ZilberPink.Legendre
