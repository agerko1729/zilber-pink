import ZilberPink.EllipticMotionCompose
import ZilberPink.ModularDescentWitness
import ZilberPink.MotionRealizationCompare

/-!
# Conjugating the jets of rational functions at a moving ordinary point
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

def ratio (p q : Polynomial ℂ) (z : ℂ) := p.eval z / q.eval z

private def center (x t : ℂ) (_ : Unit) := x + t

private theorem center_ode (σ : ArithmeticAut) (x : ℂ) :
    ConjugateODE σ.toRingEquiv (center x) (center (σ x)) := by
  have ha (y : ℂ) (i : Unit) : AnalyticAt ℂ (fun t => center y t i) 0 := analyticAt_const.add analyticAt_id
  refine ⟨ha _,ha _,?_,fun i => ?_⟩
  · intro i;simp [center]
  have h (y t) : deriv (fun z => center y z i) t = 1 := ((hasDerivAt_id t).const_add y).deriv
  exact (RationalPair.const (σ:=σ.toRingEquiv) (x:=center x) (y:=center (σ x)) 1).congr
    (.of_forall fun t => (h _ t).symm) (.of_forall fun t => (map_one _).trans (h _ t).symm)

private theorem poly_pair (σ : ArithmeticAut) (x : ℂ) (p : Polynomial ℂ) :
    RationalPair σ.toRingEquiv (center x) (center (σ x))
      (fun t => p.eval (x+t)) (fun t => σ (p.eval (σ.symm (σ x+t)))) := by
  have hv : RationalPair σ.toRingEquiv (center x) (center (σ x)) (fun t => x+t) (fun t => σ x+t) :=
    RationalPair.coord ()
  have hp (k : ℕ) : RationalPair σ.toRingEquiv (center x) (center (σ x))
      (fun t => (x+t)^k) (fun t => (σ x+t)^k) := by
    induction k with
    | zero => simpa only [pow_zero,map_one] using
        RationalPair.const (σ:=σ.toRingEquiv) (x:=center x) (y:=center (σ x)) 1
    | succ k ih => simpa only [pow_succ] using ih.mul hv
  simp_rw [Polynomial.eval_eq_sum_range,map_sum,map_mul,map_pow,σ.apply_symm_apply]
  exact RationalPair.sum _ _ _ fun i _ => (RationalPair.const _).mul (hp i)

theorem ratio_pair (σ : ArithmeticAut) (p q : Polynomial ℂ) (h : q.eval x ≠ 0) :
    GermPair σ (fun t => ratio p q (x+t)) (fun t => σ (ratio p q (σ.symm (σ x+t)))) := by
  have hi := (poly_pair σ x q).inv (by simpa only [add_zero] using h)
    (by simpa only [add_zero,σ.symm_apply_apply,map_ne_zero] using h)
  have ht := ((poly_pair σ x p).mul hi).germPair (center_ode σ x)
  simpa only [ratio,map_div₀,div_eq_mul_inv,map_mul,map_inv₀] using ht

theorem ratio_map (σ : ArithmeticAut) (p q : Polynomial ℂ) (z : ℂ) :
    ratio (p.map σ.toRingHom) (q.map σ.toRingHom) (σ z) = σ (ratio p q z) := by
  unfold ratio
  rw [map_div₀]
  exact congrArg₂ (fun a b : ℂ => a / b) (Polynomial.eval_map_apply σ.toRingHom z) (Polynomial.eval_map_apply σ.toRingHom z)
end EllipticMotion
end
end ZilberPink.Fuchsian
