import ZilberPink.VolumeIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import ZilberPink.ThresholdOptimization

/-!
# The distance defined by the normalized valuation
-/

/-!
## Optimizing the threshold split to construct a pseudometric
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (x y z : X) {a b : ℝ}

theorem scaled_deriv (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => V.U x y (a*s)/a) (-(2*V.F x y (a*t))) t := by
  have he := ((V.U_deriv x y (a*t)).comp t ((hasDerivAt_id t).const_mul a)).div_const a
  simpa only [mul_one,mul_div_cancel_right₀ _ ha,Function.comp_apply,id_eq] using he

theorem split (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (s : ℝ) :
    V.U x z s ≤ V.U x y (a*s)/a + V.U y z (b*s)/b := by
  let f (t : ℝ) := V.U x z t - (V.U x y (a*t)/a + V.U y z (b*t)/b)
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg (fun t =>
    (V.U_deriv x z t).sub ((V.scaled_deriv x y ha.ne' t).add (V.scaled_deriv y z hb.ne' t)))
    (fun t => by
      have hh := V.F_triangle x y z (a*t) (b*t)
      rw [← add_mul,hab,one_mul] at hh
      simp only [Pi.zero_apply]
      linarith only [hh])
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop s).and (V.U_large x z)).exists
  have h := hm ht
  unfold f at h
  linarith only [h,he,div_nonneg (V.U_nonneg x y (a*t)) ha.le,div_nonneg (V.U_nonneg y z (b*t)) hb.le]

theorem split_sq (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) : V.E x z ≤ V.E x y/a + V.E y z/b := by
  have h₁ := V.split x y z ha hb hab 0
  have h₂ := V.split z y x hb ha (by linarith only [hab]) 0
  simp only [mul_zero] at h₁ h₂
  simp only [E,add_div]
  linarith only [h₁,h₂]

end Volume

end
end ZilberPink.Transport

/-! ## The metric and its squared distance -/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

/-- The pseudometric is defined by the symmetric integrated gain.
    Metric completion identifies any points at zero distance. -/
@[instance_reducible]
def metric : PseudoMetricSpace X where
  dist x y := Real.sqrt (V.E x y)
  dist_self x := by rw [V.E_self,Real.sqrt_zero]
  dist_comm x y := by rw [V.E_symm]
  dist_triangle x y z := by
    apply optimize_split (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    intro a b ha hb hab
    simp only [Real.sq_sqrt (V.E_nonneg _ _)]
    exact V.split_sq x y z ha hb hab

theorem dist_sq (x y : X) :
    letI := V.metric
    dist x y ^ 2 = V.E x y := Real.sq_sqrt (V.E_nonneg x y)

end Volume

end
end ZilberPink.Transport
