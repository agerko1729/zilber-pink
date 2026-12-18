import ZilberPink.IntegralExtension
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace ZilberPink.PrimeChart

/-- Over a polynomial base, any root of the specialized minimal polynomial is
attained by the integral element at some complex point above the base point. -/
theorem lift_root {d : ℕ} {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra (MvPolynomial (Fin d) ℂ) B] [IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) B]
    [FaithfulSMul (MvPolynomial (Fin d) ℂ) B] [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B]
    (x : B) (t : Fin d → ℂ) (z : ℂ)
    (hz : (minpoly (MvPolynomial (Fin d) ℂ) x).eval₂ (MvPolynomial.eval t) z = 0) :
    ∃ g : B →ₐ[ℂ] ℂ,
      (∀ a, g (algebraMap (MvPolynomial (Fin d) ℂ) B a) = MvPolynomial.eval t a) ∧ g x = z := by
  let A := MvPolynomial (Fin d) ℂ
  let e : Polynomial A →ₐ[A] B := Polynomial.aeval x
  let f := e.rangeRestrict.restrictScalars ℂ
  let q := Polynomial.aevalTower (MvPolynomial.aeval t : A →ₐ[ℂ] ℂ) z
  have hs : Function.Surjective f := e.rangeRestrict_surjective
  have hq : q (minpoly A x) = 0 := hz
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker q.toRingHom := by
    intro p hp
    have he : Polynomial.aeval x p = 0 := congrArg Subtype.val hp
    obtain ⟨s, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) he
    change q (minpoly A x * s) = 0
    rw [map_mul, hq, zero_mul]
  have : Algebra.IsIntegral e.range B := Algebra.IsIntegral.tower_top A
  obtain ⟨g, hg⟩ := lift_point (B := B) Subtype.val_injective (AlgHom.liftOfSurjective f hs q hk)
  have H (p : Polynomial A) : g (Polynomial.aeval x p) = q p :=
    (hg (f p)).trans (AlgHom.liftOfSurjective_apply f hs q hk p)
  refine ⟨g, fun a => ?_, ?_⟩
  · simpa [q] using H (Polynomial.C a)
  · simpa [q] using H Polynomial.X

end ZilberPink.PrimeChart
