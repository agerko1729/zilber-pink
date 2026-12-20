import ZilberPink.SchneiderVectorField
import ZilberPink.SchneiderEntry
import ZilberPink.SchneiderPole

/-!
# The integral table as an iterated derivative
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

private theorem iterated_row {s : ℂ} {F : ℕ → ℂ → ℂ}
    (h : ∀ r, deriv (F r) =ᶠ[𝓝 0] (fun z => s*F (r+1) z)) (n r : ℕ) :
    iteratedDeriv n (F r) 0 = s^n*F (r+n) 0 := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',((h r).iteratedDeriv n).eq_of_nhds,iteratedDeriv_const_mul_field,ih,
      show r+1+n = r+(n+1) by omega,pow_succ',mul_assoc]

namespace Curve.Center

variable {D : Curve} (u : D.Center)

def Xf (a β z : ℂ) := a*D.xFn (u.z+β*z)
def Yf (a β z : ℂ) := a*D.yFn (u.z+β*z)

private theorem dynamics {a d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0) (β : ℂ) :
    ∀ᶠ z in 𝓝 (0:ℂ),
      HasDerivAt (u.Xf a β) ((a*d*D.w)⁻¹ * (d*β) * a * u.Yf a β z) z ∧
      HasDerivAt (u.Yf a β) ((a*d*D.w)⁻¹ * (d*β) * (6*(u.Xf a β z)^2+a^2*(-D.G/2))) z := by
  have ht : Tendsto (fun z : ℂ => u.z+β*z) (𝓝 0) (𝓝 u.z) := by
    simpa using (show ContinuousAt (fun z : ℂ => u.z+β*z) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually (D.L.isClosed_lattice.isOpen_compl.mem_nhds u.regular),
    ht.eventually ((D.y_analytic u.regular).continuousAt.eventually_ne u.hy)] with z hz hn
  have he := ((hasDerivAt_id' z).const_mul β).const_add u.z
  constructor
  · refine (((D.x_deriv hz).comp z he).const_mul a).congr_deriv ?_
    unfold Yf
    field_simp [ha,hd,D.hw]
  refine (((D.y_deriv hz hn).comp z he).const_mul a).congr_deriv ?_
  unfold Xf
  field_simp [ha,hd,D.hw]
  ring

def trajectory {L : ℕ} (a d β : ℂ) (c : Grid L → ℤ) (r : ℕ) (z : ℂ) :=
  row a (a^2*(-D.G/2)) d (d*β) (u.Xf a 1 z) (u.Yf a 1 z) (u.Xf a β z) (u.Yf a β z) c r

variable {L : ℕ} (a d β : ℂ) (c : Grid L → ℤ)

theorem zero_trajectory : u.trajectory a d β c 0 = fun z => a^(2*L)*D.signal u.z c β z := by
  funext z
  simp only [trajectory,row,datum,flow,pow_zero,mul_one,Xf,mul_pow,Curve.signal,Curve.line,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i.1.val+i.2.val ≤ 2*L := by have := i.1.isLt; have := i.2.isLt; omega
  have he : a^(2*L) = a^(2*L-(i.1.val+i.2.val))*(a^i.1.val*a^i.2.val) := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel h]
  rw [he]
  ring

theorem iterate (ha : a ≠ 0) (hd : d ≠ 0) (n : ℕ) :
    u.trajectory a d β c n 0 = (a*d*D.w)^n * (a^(2*L)*iteratedDeriv n (D.signal u.z c β) 0) := by
  let s := (a*d*D.w)⁻¹
  have he (r : ℕ) : deriv (u.trajectory a d β c r) =ᶠ[𝓝 0] (fun z => s*u.trajectory a d β c (r+1) z) := by
    filter_upwards [u.dynamics ha hd 1,u.dynamics ha hd β] with z hx hy
    rw [mul_one] at hx
    apply HasDerivAt.deriv
    unfold trajectory row
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := deriv_flow hx.1 hx.2 hy.1 hy.2 r i.1.val 0 i.2.val 0
    exact ((h.const_mul (a^(2*L-(i.1.val+i.2.val)))).const_mul (c i:ℂ)).congr_deriv (by unfold datum s; ring)
  have h := iterated_row he n 0
  rw [Nat.zero_add,zero_trajectory,iteratedDeriv_const_mul_field] at h
  rw [h,show s = (a*d*D.w)⁻¹ from rfl,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero (mul_ne_zero ha hd) D.hw)),one_mul]

end Curve.Center
end
end ZilberPink.Schneider
