import ZilberPink.ADBExp

/-!
# First-order expansion modulo lower weights

The error estimate is algebraic and independent of
the sizes of the two logarithmic parameters.
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open NormedSpace
open scoped Matrix.Norms.Frobenius

def diff (T : Mat r) (z t : ℂ) := z • (T*E.N) - t • (F.N*T)

theorem diff_weight {T : Mat r} {k : ℤ} (h : T ∈ E.weight F k) (z t : ℂ) :
    E.diff F T z t ∈ E.weight F (k-2) := by
  have hu := E.weight_mul E h E.n_weight
  have hv := E.weight_mul F F.n_weight h
  rw [show (-2:ℤ)+k = k-2 by omega] at hu
  rw [← sub_eq_add_neg] at hv
  let W := E.weight F (k-2)
  exact W.sub_mem (W.smul_mem _ hu) (W.smul_mem _ hv)

theorem diff_filt {T : Mat r} {k : ℤ} (h : T ∈ E.filt F k) (z t : ℂ) :
    E.diff F T z t ∈ E.filt F (k-1) := by
  have hu := E.filt_mul E h E.n_filt
  have hv := E.filt_mul F F.n_filt h
  rw [show (-1:ℤ)+k = k-1 by omega] at hu
  rw [← sub_eq_add_neg] at hv
  let W := E.filt F (k-1)
  exact W.sub_mem (W.smul_mem _ hu) (W.smul_mem _ hv)

theorem twist_deriv (T : Mat r) (z t u : ℂ) :
    HasDerivAt (fun v => E.twist F T (v*z) (v*t)) (E.twist F (E.diff F T z t) (u*z) (u*t)) u := by
  let L := -t • F.N
  let R := z • E.N
  have he (A : Mat r) (v : ℂ) : E.twist F A (v*z) (v*t) = exp (v • L)*A*exp (v • R) := by
    simp only [twist,phase,L,R,smul_smul,mul_neg]
  have hh : E.diff F T z t = L*T + T*R := by
    simp only [diff,L,R,smul_mul_assoc,mul_smul_comm]
    module
  simp only [he,hh]
  have hd := ((hasDerivAt_exp_smul_const L u).mul_const T).fun_mul (hasDerivAt_exp_smul_const' R u)
  simpa only [mul_add,add_mul,mul_assoc] using hd

theorem twist_first {T : Mat r} {z t : ℂ} {k : ℤ} (h : E.diff F T z t ∈ E.weight F k) :
    E.twist F T z t - T - E.diff F T z t ∈ E.weight F (k-2) := by
  let D := E.diff F T z t
  apply (E.weight_iff F _ _).mpr
  intro s hs
  let L := (E.entry F s).toContinuousLinearMap
  let f := fun v : ℂ => L (E.twist F T (v*z) (v*t) - v • D)
  have hd (v : ℂ) : HasDerivAt f 0 v := by
    have he := (E.weight_iff F _ _).mp (E.twist_lower F h (v*z) (v*t)) s hs
    have hh := (E.twist_deriv F T z t v).sub ((hasDerivAt_id v).smul_const D)
    rw [one_smul] at hh
    rw [← he]
    exact L.hasFDerivAt.comp_hasDerivAt v hh
  have he := is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv) 1 0
  have hz : E.twist F T 0 0 = T := by simp [twist,phase]
  simp only [f,one_mul,zero_mul,hz,one_smul,zero_smul,sub_zero] at he
  change L (E.twist F T z t - T - D) = 0
  rw [sub_right_comm,map_sub,he,sub_self]

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
