import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import ZilberPink.PlotEquations

/-!
# Complex points over a polynomial normalization

A prescribed nonzero function on the integral extension is
nonzero on every lift outside a polynomial exceptional set.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n d : ℕ}

/-- Coordinate algebra of affine space over the complex numbers. -/
abbrev Pol (d : ℕ) := MvPolynomial (Fin d) ℂ

theorem frequently_eval_ne {p : Pol d} (hp : p ≠ 0) (t : Vec d) :
    ∃ᶠ v in 𝓝 t, MvPolynomial.eval v p ≠ 0 := by
  by_contra! he
  have ha : AnalyticOnNhd ℂ (fun v : Vec d => MvPolynomial.eval v p) univ := by
    intro x _
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  have h := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ t) he
  exact hp (MvPolynomial.funext (fun v => (h (mem_univ v)).trans (map_zero _).symm))

variable {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra (Pol d) B] {g : B →ₐ[ℂ] ℂ} {t : Vec d}

/-- The character restricts to evaluation at t. -/
def Above (g : B →ₐ[ℂ] ℂ) (t : Vec d) : Prop :=
  ∀ p : Pol d, g (algebraMap (Pol d) B p) = MvPolynomial.eval t p

theorem exists_above [IsScalarTower ℂ (Pol d) B] (g : B →ₐ[ℂ] ℂ) :
    ∃ t : Vec d, Above g t := by
  let f := g.comp (IsScalarTower.toAlgHom ℂ (Pol d) B)
  exact ⟨f ∘ MvPolynomial.X, fun p => AlgHom.congr_fun (MvPolynomial.aeval_unique f) p⟩

theorem Above.root (hg : Above g t) (x : B) :
    (minpoly (Pol d) x).eval₂ (MvPolynomial.eval t) (g x) = 0 := by
  have he : g.toRingHom.comp (algebraMap (Pol d) B) = MvPolynomial.eval t := RingHom.ext hg
  rw [← he]
  change (minpoly (Pol d) x).eval₂ (g.toRingHom.comp _) (g.toRingHom x) = 0
  rw [← Polynomial.hom_eval₂]
  exact (congrArg g (minpoly.aeval (Pol d) x)).trans (map_zero g)

theorem exists_base_test [IsDomain B] [Algebra.IsIntegral (Pol d) B] {b : B} (hb : b ≠ 0) :
    ∃ p : Pol d, p ≠ 0 ∧ ∀ (t : Vec d) (g : B →ₐ[ℂ] ℂ),
      Above g t → MvPolynomial.eval t p ≠ 0 → g b ≠ 0 := by
  let I : Ideal B := Ideal.span {b}
  have hn := Ideal.comap_ne_bot_of_integral_mem (I := I) hb (Ideal.subset_span (mem_singleton b))
    (Algebra.IsIntegral.isIntegral (R := Pol d) b)
  obtain ⟨p, hp, hp'⟩ := (I.comap (algebraMap (Pol d) B)).ne_bot_iff.mp hn
  change algebraMap (Pol d) B p ∈ Ideal.span {b} at hp
  obtain ⟨c, he⟩ := Ideal.mem_span_singleton.mp hp
  refine ⟨p, hp', fun t g hg h h' => h ?_⟩
  rw [← hg, he, map_mul, h', zero_mul]

end ZilberPink.PrimeChart
