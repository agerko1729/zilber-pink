import ZilberPink.QCCurve
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Velocity of the curve and of its image under a chart
-/

namespace ZilberPink.Separation.Curve

variable {d n : ℕ}

noncomputable def velocity (d : ℕ) (z : ℂ) : Point d := fun i =>
  path d z i * (-(↑(d+1) : ℂ) * z^d - (↑(i.val+1) : ℂ) * z^i.val)

theorem path_deriv (d : ℕ) (z : ℂ) : HasDerivAt (path d) (velocity d z) z := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have he := ((((hasDerivAt_id z).pow (d+1)).neg).sub ((hasDerivAt_id z).pow (i.val+1))).cexp
  simpa only [path,velocity,id_eq,mul_one,Nat.add_sub_cancel,neg_mul,Pi.pow_apply,Pi.neg_apply,Pi.sub_apply] using he

theorem arc_deriv (d : ℕ) (s z : ℂ) : HasDerivAt (arc d s) (s • velocity d z) z :=
  ((path_deriv d z).sub_const 1).const_smul s

theorem deriv_chart (g : Point d → Point n) (s z : ℂ) (ha : AnalyticAt ℂ g (arc d s z)) (i : Fin n) :
    deriv (fun t => g (arc d s t) i) z =
      ∑ j : Fin d, (s * velocity d z j) * fderiv ℂ g (arc d s z) (Pi.single j 1) i := by
  have ht := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt z (arc_deriv d s z)
  have he := (hasDerivAt_pi.mp ht i).deriv
  have hv : s • velocity d z = ∑ j, (s * velocity d z j) • Pi.single j 1 := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  rw [hv,map_sum] at he
  simpa only [Function.comp_apply,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he

end ZilberPink.Separation.Curve
