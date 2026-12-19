import ZilberPink.QTTrajectory
import ZilberPink.ImplicitDerivative
import ZilberPink.DefinedOverAlgebraics

/-!
# Including the inverse of a regular denominator

A rational differential equation with denominator nonzero
at the center becomes polynomial in one additional coordinate.
-/

namespace ZilberPink.Separation

open Filter MvPolynomial Specialization
open scoped Topology

local notation "K" => algebraicClosure ℚ ℂ
abbrev AlgPol (n : ℕ) := MvPolynomial (Fin n) K

variable {n : ℕ} {F : Fin n → AlgPol n} {D : AlgPol n} {γ : ℂ → Fin n → ℂ}

def FollowsRational (γ : ℂ → Fin n → ℂ) (F : Fin n → AlgPol n) (D : AlgPol n) : Prop :=
  AnalyticAt ℂ γ 0 ∧ value (γ 0) D ≠ 0 ∧
    ∀ᶠ z in 𝓝 0, ∀ i, deriv (fun t => γ t i) z = value (γ z) (F i) / value (γ z) D

noncomputable def withInverse (D : AlgPol n) (γ : ℂ → Fin n → ℂ) (z : ℂ) : Fin (n+1) → ℂ :=
  Fin.cons (value (γ z) D)⁻¹ (γ z)

private noncomputable def liftField (F : Fin n → AlgPol n) (D : AlgPol n) : Fin (n+1) → AlgPol (n+1) :=
  Fin.cons (-(X 0)^3 * rename Fin.succ (∑ i, pderiv i D * F i))
    (fun i => rename Fin.succ (F i) * X 0)

noncomputable def polynomialField (F : Fin n → AlgPol n) (D : AlgPol n) : PolyField (n+1) :=
  fun i => (liftField F D i).map (algebraMap K ℂ)

theorem polynomialField_alg (F : Fin n → AlgPol n) (D : AlgPol n) (i j) :
    IsAlgebraic ℚ ((polynomialField F D i).coeff j) :=
  Chow.algebraic_map _ _

theorem withInverse_alg (D : AlgPol n) (hx : ∀ i, IsAlgebraic ℚ (γ 0 i)) :
    ∀ i, IsAlgebraic ℚ (withInverse D γ 0 i) :=
  Fin.cases (algebraic_value hx D).inv hx

private theorem value_shift (x : Fin n → ℂ) (z : ℂ) (p : AlgPol n) :
    value (Fin.cons z x) (rename Fin.succ p) = value x p := by
  simp only [value,coe_eval₂Hom,eval₂_rename]
  rfl

theorem FollowsRational.withInverse (h : FollowsRational γ F D) :
    Follows (Separation.withInverse D γ) (polynomialField F D) := by
  have ha {z : ℂ} (hz : AnalyticAt ℂ γ z) : AnalyticAt ℂ (fun t => value (γ t) D) z :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hz) D
  constructor
  · exact analyticAt_pi_iff.mpr (Fin.cases ((ha h.1).inv h.2.1) (analyticAt_pi_iff.mp h.1))
  filter_upwards [h.1.eventually_analyticAt, (ha h.1).continuousAt.eventually_ne h.2.1,h.2.2] with z hz hn he
  have hder := Coordinates.fderiv_value D hz 1
  change deriv (fun t => value (γ t) D) z =
    ∑ i, value (γ z) (pderiv i D) * deriv (fun t => γ t i) z at hder
  simp_rw [he,← mul_div_assoc,← Finset.sum_div] at hder
  have hval (i) : eval (Separation.withInverse D γ z) (polynomialField F D i) =
      value (Separation.withInverse D γ z) (liftField F D i) := by
    simp only [polynomialField,value,coe_eval₂Hom,eval₂_eq_eval_map]
  have hx : value (Separation.withInverse D γ z) (X 0) = (value (γ z) D)⁻¹ := by
    simp [value,Separation.withInverse]
  have ht (p : AlgPol n) : value (Separation.withInverse D γ z) (rename Fin.succ p) = value (γ z) p :=
    value_shift _ _ p
  refine Fin.cases ?_ fun i => ?_
  · change deriv (fun t => (value (γ t) D)⁻¹) z = _
    rw [deriv_fun_inv'' (ha hz).differentiableAt hn,hder,hval,liftField,Fin.cons_zero,
      map_mul,map_neg,map_pow,hx,ht,map_sum]
    simp_rw [map_mul]
    field_simp
  · change deriv (fun t => γ t i) z = _
    rw [he i,hval,liftField,Fin.cons_succ,map_mul,hx,ht,div_eq_mul_inv]

end ZilberPink.Separation
