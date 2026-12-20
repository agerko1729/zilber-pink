import ZilberPink.SpinSquareAction
import ZilberPink.EllipticMotionSolution

/-!
# Local algebraic correspondences of fundamental matrices
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open Filter
open scoped Topology Matrix.Norms.Frobenius

def Related (j : Fin 3) (G : Mat 3) (H : Mat 2) : Prop :=
  ∀ k, k ≠ j → (G * sym (H⁻¹)) k 0 = 0

def tau (H : Mat 2) : ℂ := (H⁻¹) 0 0 / (H⁻¹) 1 0

structure Branch (P Q : Finset ℂ) (A : ℂ → Mat 3) (B : ℂ → Mat 2) where
  x : ℂ
  j : Fin 3
  G : ℂ → Mat 3
  H : ℂ → Mat 2
  f : ℂ → ℂ
  p : MvPolynomial (Fin 2) ℂ
  hx : x ∉ P
  hy : f 0 ∉ Q
  hf : AnalyticAt ℂ f 0
  hp : p ≠ 0
  eqn : ∀ᶠ t in 𝓝 0, MvPolynomial.eval ![x+t,f t] p = 0
  linearG : ∀ᶠ t in 𝓝 x, Infinitesimal.LinearAt A G t
  linearH : ∀ᶠ t in 𝓝 (f 0), Infinitesimal.LinearAt B H t
  detG : (G x).det ≠ 0
  detH : (H (f 0)).det ≠ 0
  relation : ∀ᶠ t in 𝓝 0, Related j (G (x+t)) (H (f t))
  denom : ((H (f 0))⁻¹) 1 0 ≠ 0
  moving : deriv (fun t => tau (H (f t))) 0 ≠ 0

end
end ZilberPink.Fuchsian.SpinSquare
