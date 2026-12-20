import ZilberPink.FilteredPolynomialTransfer

/-!
# Polynomial equation for a meromorphic horizontal comparison
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

namespace Filtered

/-- The two connections and the change of basis may have different
denominators D, E and H. -/
def gaugeOp (D E H : Polynomial K) (U V T : PM r K) :=
  (D*E*H) • T.map Polynomial.derivative - (D*E*H.derivative) • T -
    (H*D) • (V*T) + (H*E) • (T*U)

theorem spec_gauge (D E H : Polynomial K) (U V T : PM r K) :
    specialize φ (gaugeOp D E H U V T) =
      gaugeOp (D.map φ) (E.map φ) (H.map φ) (specialize φ U) (specialize φ V) (specialize φ T) := by
  simp only [gaugeOp,map_add,map_sub,map_mul,spec_smul,spec_derivative,Polynomial.map_mul,← Polynomial.derivative_map]

variable {a b : ℕ} {N Q T : PolMat r} {t : ℂ}

theorem eval_gauge (ha : Clears P a N A) (hb : Clears P b Q B) (hF : Clears P e T F) (ht : t ∉ P) :
    evaluate (gaugeOp (polePolynomial P ^ a) (polePolynomial P ^ b) (polePolynomial P ^ e) N Q T) t =
      (poles P t ^ a * poles P t ^ b * (poles P t ^ e)^2) • (deriv F t - (B t * F t - F t * A t)) := by
  simp only [gaugeOp,eval_add,evaluate_sub,evaluate_smul,evaluate_mul,Polynomial.eval_mul,Polynomial.eval_pow,
    eval_polePolynomial,first hF ht,ha t ht,hb t ht,hF t ht,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul]
  module

theorem gauge_iff (ha : Clears P a N A) (hb : Clears P b Q B) (hF : Clears P e T F) :
    Horizontal P A B F ↔ gaugeOp (polePolynomial P ^ a) (polePolynomial P ^ b) (polePolynomial P ^ e) N Q T = 0 := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    apply coefficient_zero (P := P)
    intro t ht
    have hd : deriv F t = B t * F t - F t * A t := (h t ht).deriv
    rw [eval_gauge ha hb hF ht,hd,sub_self,smul_zero]
    rfl
  intro he t ht
  have hx : poles P t ≠ 0 := (poles_ne_zero _ _).mpr ht
  have hk := eval_gauge ha hb hF ht
  rw [he,show evaluate (0 : PolMat r) t = 0 from map_zero (Polynomial.evalRingHom t).mapMatrix] at hk
  have hn := mul_ne_zero (mul_ne_zero (pow_ne_zero a hx) (pow_ne_zero b hx)) (pow_ne_zero 2 (pow_ne_zero e hx))
  exact (hF.differentiable ht).hasDerivAt.congr_deriv (sub_eq_zero.mp ((smul_eq_zero.mp hk.symm).resolve_left hn))

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
