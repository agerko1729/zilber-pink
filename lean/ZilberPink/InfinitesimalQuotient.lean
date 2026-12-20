import ZilberPink.InfinitesimalFamilies

/-!
# The numerator of the parameter derivative with mobile punctures
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Family

open PlaneFlag
variable {P : Finset ℂ} {l : ℕ} {d : Fin r → ℤ} {m : ℤ} {a x : ℂ}

variable {u : ℂ → Scalar (l+1)} {v : ℂ → Columns d ((l:ℤ)-1) → ℂ}

def system (u : ℂ → Scalar (l+1)) (v : ℂ → Columns d ((l:ℤ)-1) → ℂ) (z : ℂ × ℂ) :=
  ((poly (u z.1)).eval z.2)⁻¹ • polynomialFamily v z

def differential (u : ℂ → Scalar (l+1)) (v : ℂ → Columns d ((l:ℤ)-1) → ℂ) (a : ℂ) :=
  poly (u a) • assemble d (l-1) (speed v a) - poly (speed u a) • assemble d (l-1) (v a)

theorem differential_profile (u : ℂ → Scalar (l+1)) (v : ℂ → Columns d ((l:ℤ)-1) → ℂ) (a : ℂ) :
    Profile d (2*(l:ℤ)-1) (differential u v a) := by
  have hd (w : Scalar (l+1)) : poly w ≠ 0 → ((poly w).natDegree:ℤ) ≤ l := fun _ => by exact_mod_cast poly_degree w
  rw [differential,show 2*(l:ℤ)-1=l+(l-1) by ring]
  exact ((profile_assemble (speed v a)).smul (hd (u a))).sub ((profile_assemble (v a)).smul (hd (speed u a)))

theorem system_analytic (hu : RegularAt u a) (hv : RegularAt v a) (hD : poly (u a) = polePolynomial P)
    (hx : x ∉ P) : AnalyticAt ℂ (system u v) (a,x) := by
  have hn : (poly (u a)).eval x ≠ 0 := by rw [hD,eval_polePolynomial];exact (poles_ne_zero _ _).mpr hx
  exact ((hu.poly_analytic x).inv hn).fun_smul (hv.analytic x)

theorem system_clears (hD : poly (u a) = polePolynomial P) :
    Clears P 1 (assemble d (l-1) (v a)) (fun t => system u v (a,t)) := by
  intro t ht
  simp only [system,polynomialFamily,hD,eval_polePolynomial,pow_one,smul_smul,
    mul_inv_cancel₀ ((poles_ne_zero _ _).mpr ht),one_smul]

theorem differential_clears (hu : RegularAt u a) (hv : RegularAt v a) (hD : poly (u a) = polePolynomial P) :
    Clears P 2 (differential u v a) (parameterDerivative (system u v) a) := by
  intro t ht
  have hd := hu.poly_derivative t
  have hp : (poly (u a)).eval t ≠ 0 := by rw [hD,eval_polePolynomial];exact (poles_ne_zero _ _).mpr ht
  have he : (fun w => polynomialFamily v (w,t)) =ᶠ[𝓝 a] fun w => (poly (u w)).eval t • system u v (w,t) := by
    filter_upwards [hd.continuousAt.eventually_ne hp] with w hw
    rw [system,smul_smul,mul_inv_cancel₀ hw,one_smul]
  have h' := parameter_deriv (system_analytic hu hv hD ht)
  have hk := (hv.first t).unique ((hd.fun_smul h').congr_of_eventuallyEq he)
  have hs := system_clears (v := v) hD t ht
  simp only [differential,evaluate_sub,evaluate_smul,hk,hs,hD,eval_polePolynomial,pow_one,smul_add,smul_smul,pow_two]
  rw [mul_comm (poles P t) ((poly (speed u a)).eval t),add_sub_cancel_right]

end Family

end Infinitesimal
end
end ZilberPink.Fuchsian
