import ZilberPink.PlaneBracketInverse
import ZilberPink.PlaneVariationAdapted
import ZilberPink.LogDegreeVariation
import ZilberPink.LieDescentScalar

/-! The transformed connection matrix and its common polynomial numerator. -/

namespace ZilberPink.Coordinates

open Matrix PlaneVariation PlaneFlag Fuchsian HodgeMinors
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace PlaneFlag

variable {d b : ℕ} (B : PolMat d)

def derivative (B : PolMat d) : PolMat d := fun i j => (B i j).derivative

theorem hasDerivAt_evaluate (z : ℂ) : HasDerivAt (evaluate B) (evaluate (derivative B) z) z := by
  have h := (frobenius_analytic (analytic_evaluate B z)).differentiableAt.hasDerivAt
  refine h.congr_deriv (Matrix.ext fun i j => ?_)
  exact ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt z h).unique ((B i j).hasDerivAt z)

theorem DegreeLE.deriv (h : DegreeLE B b) : DegreeLE (derivative B) b :=
  fun i j => (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i j))

theorem evaluate_sub (C : PolMat d) (z : ℂ) : evaluate (B-C) z = evaluate B z - evaluate C z :=
  map_sub (Polynomial.evalRingHom z).mapMatrix B C

theorem denominator_degree (P : Finset ℂ) : (polePolynomial P).natDegree ≤ P.card :=
  (Polynomial.natDegree_prod_le _ _).trans_eq (by simp)

end PlaneFlag

namespace PlaneVariation.Global

variable {X : Type} [TopologicalSpace X] {n d b : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {hf : Curve M P f} (F : Global V hf)
    (B : PolMat d) (hn : ∀ z, (evaluate B z).det ≠ 0)

theorem reframe_C (x : X) (z : ℂ) : evaluate B z * (F.reframe B hn).C x z = F.C x z := by
  change evaluate B z * ((F.F z * evaluate B z)⁻¹ * _) = _
  rw [Matrix.mul_inv_rev,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hn z))]
  rfl

theorem reframe_connection {z : ℂ} (hz : z ∉ P) :
    (F.reframe B hn).connection z =
      (evaluate B z)⁻¹ * (F.connection z * evaluate B z - evaluate (PlaneFlag.derivative B) z) := by
  let G := F.reframe B hn
  have h := (hasDerivAt_evaluate B z).fun_mul (G.equation_self hz)
  have he : (fun t => evaluate B t * G.C (f z) t) = F.C (f z) := funext (F.reframe_C B hn (f z))
  rw [he] at h
  have hh := h.unique (F.equation_self hz)
  rw [← F.reframe_C B hn (f z) z] at hh
  change _ + evaluate B z * (G.connection z * G.C (f z) z) =
    F.connection z * (evaluate B z * G.C (f z) z) at hh
  have hu := congrArg (fun A : Mat d => A * G.F z) hh
  simp only [G.C_self,add_mul,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (G.basis z)),mul_one] at hu
  rw [← hu,add_sub_cancel_left,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hn z))]

theorem bounded_connection (D : (V.planeAtlas hf).Splitting) (hb : DegreeLE B b) :
    ∃ N : PolMat d, DegreeLE N (P.card + 2*d*(3*P.card+2) + (d+1)*b) ∧
      ∀ z ∉ P, evaluate N z = poles P z • (reframe D.frame B hn).connection z := by
  let F : Global V hf := D.frame
  obtain ⟨L,hL,h⟩ := (F.presentation D.regular D.invertible).some.numerator
  change DegreeLE L (P.card + 2*d*(3*P.card+2)) at hL
  change ∀ z ∉ P, evaluate L z = poles P z • F.connection z at h
  obtain ⟨R,hR,hr⟩ := hb.inverse hn
  refine ⟨R * (L * B - polePolynomial P • PlaneFlag.derivative B),?_,fun z hz => ?_⟩
  · have hd := (hb.deriv).smul (denominator_degree P)
    refine (hR.mul ((hL.mul hb).sub (hd.mono (by omega)))).mono ?_
    exact le_of_eq (by ring)
  rw [evaluate_mul,evaluate_sub,evaluate_smul,evaluate_mul,h z hz,hr,eval_polePolynomial,
    smul_mul_assoc,← smul_sub,mul_smul_comm,← F.reframe_connection B hn hz]

end PlaneVariation.Global
end
end ZilberPink.Coordinates
