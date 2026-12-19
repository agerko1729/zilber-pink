import ZilberPink.RayDegreeUniform

/-!
# Height variables, analytic coefficients and their conjugates
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

namespace Polynomial
variable {k d : ℕ} {R : ℝ} {f : Expr k d} {c : Args k d → ℂ}

theorem single (hc : ∀ x, ‖x‖ ≤ R → AnalyticAt ℝ c (0,x)) (b : Ex k) :
    Polynomial (fun x Y => c x * (mon Y b : ℂ)) R :=
  ⟨Unit,{()},fun _ => b,fun _ => c,fun _ _ => hc,by simp [value]⟩

theorem coeff (hc : ∀ x, ‖x‖ ≤ R → AnalyticAt ℝ c (0,x)) :
    Polynomial (fun x _ => c x) R := by
  simpa [mon] using single hc 0

theorem const (a : ℂ) : Polynomial (k := k) (d := d) (fun _ _ => a) R :=
  coeff fun _ _ => analyticAt_const

theorem coord (i : Fin k) : Polynomial (d := d) (fun _ Y => (Y i : ℂ)) R := by
  let e := cut {i} (fun _ => 1)
  have he (Y : Fin k → ℝ) : mon Y e = Y i := by simp [e,mon_cut]
  simpa only [he,one_mul] using single (d := d) (R := R) (c := fun _ => 1)
    (fun _ _ => analyticAt_const) e

theorem conjugate (hf : Polynomial f R) : Polynomial (fun x Y => star (f x Y)) R := by
  obtain ⟨A,S,p,c,hc,he⟩ := hf
  refine ⟨A,S,p,fun a x => star (c a x),fun a ha x hx => ?_,fun x Y => ?_⟩
  · exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hc a ha x hx)
  simp [he,value,star_sum,star_mul, mul_comm]

end Polynomial
end
end ZilberPink.Coordinates.JointCusp.RayDegree
