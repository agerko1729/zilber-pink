import ZilberPink.GramRadiusInvariant

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

def normalized (e j r : ℕ) (a L E c : ℝ) :=
  a*Real.log (2*(1+e))/2 + (L+128)*Real.sqrt ((a*e)^2*((j+1)*E/r)) + 2*a*e*c/r

theorem cost_le_normalized {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (e j : ℕ) {r : ℕ} (hr : 0 < r)
    (E c : ℝ) : a*cost e j r L E c / r ≤ normalized e j r a L E c := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have he : Real.sqrt (r*E) = r*Real.sqrt (E/r) := by
    rw [show (r:ℝ)*E = (r:ℝ)^2*(E/r) by field_simp, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr'.le]
  have hj : 1 ≤ Real.sqrt (j+1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ j+1 by exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hv : 0 ≤ a*e*(r:ℝ)*L*(Real.sqrt (j+1)-1)*Real.sqrt (E/r) := by positivity
  apply (div_le_iff₀ hr').mpr
  unfold cost normalized
  rw [Real.log_mul (by norm_num) (by positivity),he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),
    mul_div_assoc ((j:ℝ)+1) E,Real.sqrt_mul (by positivity : (0:ℝ) ≤ j+1),add_mul _ _ (r:ℝ),div_mul_cancel₀ _ hr'.ne']
  linarith only [hv]

theorem normalized_limit {α : Type} {f : Filter α} {e j r : α → ℕ} {a E c : α → ℝ}
    (hp : Tendsto (fun i => a i*Real.log (2*(1+e i))) f (𝓝 0))
    (he : Tendsto (fun i => (a i*e i)^2*((j i+1)*E i/r i)) f (𝓝 0))
    (hc : Tendsto (fun i => a i*e i*c i/r i) f (𝓝 0)) (L : ℝ) :
    Tendsto (fun i => normalized (e i) (j i) (r i) (a i) L (E i) (c i)) f (𝓝 0) := by
  have hh := ((hp.div_const 2).add (he.sqrt.const_mul (L+128))).add (hc.const_mul 2)
  simp only [zero_div,Real.sqrt_zero,mul_zero,add_zero] at hh
  refine hh.congr' (.of_forall fun i => ?_)
  unfold normalized
  ring

end
end ZilberPink.GramRadius
