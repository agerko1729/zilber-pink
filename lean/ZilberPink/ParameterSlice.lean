import ZilberPink.ParameterNormalized
import ZilberPink.ParameterBounds
import ZilberPink.QTPoly
import ZilberPink.LowPolynomial

/-!
# Specialization to a coordinate line with two variables left free
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace Slice
open MvPolynomial
variable {n d : ℕ} {x : Fin n → ℂ} {u : MvPolynomial (Fin (n+1)) ℂ}
    {f : MvPolynomial (Fin (n+1+1)) ℂ}

def line (x : Fin n → ℂ) : MvPolynomial (Fin (n+1)) ℂ →+* Polynomial ℂ :=
  (Polynomial.mapRingHom (MvPolynomial.eval x)).comp (finSuccEquiv ℂ n).toRingEquiv.toRingHom

def plane (x : Fin n → ℂ) (f : MvPolynomial (Fin (n+1+1)) ℂ) : Poly :=
  (finSuccEquiv ℂ (n+1) f).map (line x)

theorem value (x : Fin n → ℂ) (t z : ℂ) (f : MvPolynomial (Fin (n+1+1)) ℂ) :
    (plane x f).eval₂ (Polynomial.evalRingHom t) z = MvPolynomial.eval (Fin.cons z (Fin.cons t x)) f := by
  have he : (Polynomial.evalRingHom t).comp (line x) = MvPolynomial.eval (Fin.cons t x) :=
    RingHom.ext fun v => (eval_eq_eval_mv_eval' x t v).symm
  rw [plane,Polynomial.eval₂_map,he,← Polynomial.eval_map]
  exact (eval_eq_eval_mv_eval' _ _ _).symm

private theorem outer (h : u.totalDegree ≤ d) : (finSuccEquiv ℂ n u).natDegree ≤ d := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans h

theorem degree (h : f.totalDegree ≤ d) : (plane x f).natDegree ≤ d :=
  Polynomial.natDegree_map_le.trans (outer h)

variable {L : CoeffField} {N M H B : ℕ}

private theorem entry (h : u.totalDegree ≤ d) (k : ClearPoly L N H u) (i : ℕ) :
    ((finSuccEquiv ℂ n u).coeff i).totalDegree ≤ d ∧ ClearPoly L N H ((finSuccEquiv ℂ n u).coeff i) := by
  constructor
  · by_cases he : (finSuccEquiv ℂ n u).coeff i = 0
    · simp [he]
    exact ((Nat.le_add_right ..).trans (totalDegree_coeff_finSuccEquiv_add_le _ _ he)).trans h
  intro e
  rw [finSuccEquiv_coeff_coeff]
  exact k _

theorem bound (h : f.totalDegree ≤ d) (k : ClearPoly L N H f) (hx : ∀ j, Clear L M B (x j)) (i : ℕ) :
    CoeffBound L (N*M^d) (H+B*d+(d+1)^n) d ((plane x f).coeff i) := by
  let v := (finSuccEquiv ℂ (n+1) f).coeff i
  have hv := entry h k i
  rw [plane,Polynomial.coeff_map]
  change CoeffBound _ _ _ _ ((finSuccEquiv ℂ n v).map (MvPolynomial.eval x))
  refine ⟨Polynomial.natDegree_map_le.trans (outer hv.1),fun j => ?_⟩
  rw [Polynomial.coeff_map]
  let w := (finSuccEquiv ℂ n v).coeff j
  have hw : w.totalDegree ≤ d ∧ ClearPoly L N H w := entry hv.1 hv.2 j
  have hb : w.support.card ≤ (d+1)^n := by
    refine (Precision.support_card_bound w).trans ?_
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hw.1 1) n
  exact (hw.2.value hx hw.1).mono (Nat.add_le_add_left hb _)

end Slice
end Equation
end
end ZilberPink.Energy.Characters
