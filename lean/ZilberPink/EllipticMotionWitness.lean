import ZilberPink.EllipticMotionSolution
import ZilberPink.ModularDescentTrace

/-!
# A moving projective solution over an arithmetic value of a rational coordinate
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

variable {A : ℂ → Mat 2} {p q : Polynomial ℂ}

/-- The Taylor coefficients fixed by arithmetic automorphisms use
the coordinate of the rational function, centered at its value.
Neither the source center nor the rational function has to descend. -/
structure RelativeWitness (A : ℂ → Mat 2) (p q : Polynomial ℂ) (x : ℂ) where
  denominator : q.eval x ≠ 0
  value : IsAlgebraic ℚ (ratio p q x)
  nonsingular : deriv (ratio p q) x ≠ 0
  U : ℂ → Mat 2
  linear : ∀ᶠ t in 𝓝 x, LinearAt A U t
  invertible : (U x).det ≠ 0
  F : ℂ → Mat 2
  initial : F 0 = 1
  moving : deriv (fun t => F t 1 0) 0 ≠ 0
  rationalJets : ∀ (σ : ArithmeticAut) i j, GermPair σ (fun t => F t i j) (fun t => F t i j)
  upper : ∀ᶠ t in 𝓝 x, (U t * F (ratio p q t - ratio p q x)) 1 0 = 0

namespace RelativeWitness

variable (H : RelativeWitness A p q x)

def slope (H : RelativeWitness A p q x) (s : ℂ) :=
  H.F (s-ratio p q x) 1 0 / H.F (s-ratio p q x) 0 0

theorem slope_zero : H.slope (ratio p q x) = 0 := by simp [slope,H.initial]

theorem denominator_near : ∀ᶠ t in 𝓝 0, H.F t 0 0 ≠ 0 :=
  (H.rationalJets 1 0 0).left.continuousAt.eventually_ne (by simp [H.initial])

theorem slope_analytic : AnalyticAt ℂ H.slope (ratio p q x) :=
  ((H.rationalJets 1 1 0).left.div (H.rationalJets 1 0 0).left H.denominator_near.self_of_nhds).comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self _)

theorem slope_moving : ∃ᶠ t in 𝓝 (ratio p q x), H.slope t ≠ 0 := by
  by_contra! he
  have h : (fun z => H.F z 1 0) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(translate (ratio p q x)).eventually he,H.denominator_near] with t ht hd
    rw [slope,add_sub_cancel_left,div_eq_zero_iff] at ht
    exact ht.resolve_right hd
  exact H.moving (h.deriv_eq.trans (deriv_const ..))

end RelativeWitness
end EllipticMotion
end
end ZilberPink.Fuchsian
