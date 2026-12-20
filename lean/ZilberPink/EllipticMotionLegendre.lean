import ZilberPink.EllipticMotionParameter
import ZilberPink.ModularDescentCharts

/-!
# A fixed arithmetic Legendre germ after changing the local coordinate
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian OrbitDescent.Jet Matrix AffineLine ModularDescent FilteredLine.LineJet
open scoped MatrixGroups Matrix.Norms.Frobenius
namespace EllipticMotion
variable {P : Finset ℂ} (U : UpperCharts (model P)) {x : ℂ}

theorem legendre_pair {u : ℂ} (hu : IsAlgebraic ℚ u) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hz : f 0 ∉ twice) (hd : deriv jInvariant (f 0) ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, jInvariant (f t) = u+t) (σ : ArithmeticAut) (i j : Fin 2) :
    GermPair σ (fun t => normalized f t i j) (fun t => normalized f t i j) := by
  have h₁ (k : ℕ) : IsAlgebraic ℚ ((Polynomial.X : Polynomial ℂ).coeff k) := by
    rw [Polynomial.coeff_X]
    split <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  have h₂ (k : ℕ) : IsAlgebraic ℚ ((1 : Polynomial ℂ).coeff k) := by
    rw [Polynomial.coeff_one]
    split <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  have hh : ∀ᶠ t in 𝓝 0, (Polynomial.X : Polynomial ℂ).eval (u+t) =
      (1 : Polynomial ℂ).eval (u+t) * jInvariant (f t) :=
    he.mono fun _ h => by rw [Polynomial.eval_X,Polynomial.eval_one,one_mul,h]
  exact normalized_pair hz σ (branch_ode h₁ h₂ hu hf hz (by simp) hd hh σ) i j

open PlaneVariation

theorem column_at_value {A : ℂ → Mat 2} {C : Realization U.variation A}
    (h : FlatForm.Adapted C (fun _ => 1)) (hx : x ∉ P)
    (ha : IsAlgebraic ℚ (modularFunction U x)) (hd : deriv (modularFunction U) x ≠ 0) :
    ∃ W F : ℂ → Mat 2, (∀ᶠ t in 𝓝 x, Infinitesimal.LinearAt A W t) ∧ (W x).det ≠ 0 ∧
      F 0 = 1 ∧ deriv (fun t => F t 1 0) 0 ≠ 0 ∧
      (∀ (σ : ArithmeticAut) i j, GermPair σ (fun t => F t i j) (fun t => F t i j)) ∧
      ∀ᶠ t in 𝓝 x, (W t * F (modularFunction U t - modularFunction U x)) 1 0 = 0 := by
  obtain ⟨T,f,hf,hz,hv,hs,he,ht⟩ := parameter_at_value U hx hd
  let g := fun t => f (modularFunction U (x+t) - modularFunction U x)
  have h₀ : g 0 = f 0 := by simp only [g,add_zero,sub_self]
  have hg : ∀ᶠ t in 𝓝 0, CM.frac T (U.value (PlaneVariation.line P x) (PlaneVariation.line P (x+t))) =
      (Patch.pick (g 0)).value (g t) := by
    rw [h₀];exact (translate x).eventually ht
  obtain ⟨W,hW,hn,hj⟩ := adapted_column h hx (h₀.symm ▸ hz) hg
  refine ⟨W,normalized f,hW,hn,initial hz,by rwa [normalized_speed hf hz],legendre_pair ha hf hz hv he,untranslate ?_⟩
  have hh (t) : normalized g t = normalized f (modularFunction U (x+t) - modularFunction U x) := by
    unfold normalized PlaneGraph.along
    rw [h₀]
  exact hj.mono fun t h => by rwa [hh] at h
end EllipticMotion
end
end ZilberPink.Legendre
