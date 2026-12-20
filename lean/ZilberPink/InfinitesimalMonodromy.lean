import ZilberPink.InfinitesimalQuotient
import ZilberPink.InfinitesimalUniversal
import ZilberPink.FirstMonodromyActual

/-!
# Polynomial equations for the kernel of the framed monodromy differential
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Family

open PlaneFlag
variable {P : Finset ℂ} {l : ℕ} {d : Fin r → ℤ} {m : ℤ} {a x : ℂ}

variable {u : ℂ → Scalar (l+1)} {v : ℂ → Columns d ((l:ℤ)-1) → ℂ}

open PathCover Equations
variable {L : ℂ → Mat r}

/-- The coordinate of the mark is held fixed. Punctures and bases
of the marked fiber can move. The splitting and spectral hypotheses
are imposed only on the central connection. -/
theorem monodromy_iff_polynomials (hu : RegularAt u a) (hv : RegularAt v a) (hD : poly (u a) = polePolynomial P)
    (hs : NormalSplit P (fun t => system u v (a,t)) d) (root : Fin l → ℂ) (hr : Injective root)
    (he : Finset.univ.image root = P) (x : punctured P) (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) :
    (∀ γ : Path x x, HasDerivAt (framedReturn (system u v) γ L) 0 a) ↔
      ∀ s i, MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (values d root (assemble d (l-1) (v a)) (differential u v a) x.val (deriv L a * (L a)⁻¹))
        (polynomials d l s i) = 0 :=
  (framed_iff_derivative (fun _ h => system_analytic hu hv hD h) hl hd x).symm.trans
    (framed_iff_polynomials root hr he x.property hs (system_clears hD) (differential_clears hu hv hD)
      (profile_assemble (v a)) (differential_profile u v a))

/-- This version permits equations with coefficients in any commutative
ring. The entries of the forcing numerator and the marked matrix
are linear in the parameter velocity. -/
theorem monodromy_iff_equations {K : Type} [CommRing K] (φ : K →+* ℂ)
    (D : Polynomial K) (N M : PM r K) (y : K) (H : Matrix (Fin r) (Fin r) K)
    (hu : RegularAt u a) (hv : RegularAt v a) (hD : poly (u a) = polePolynomial P)
    (hs : NormalSplit P (fun t => system u v (a,t)) d) (x : punctured P)
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) (hc : P.card = l)
    (h₁ : D.map φ = poly (u a)) (h₂ : specialize φ N = assemble d (l-1) (v a))
    (h₃ : specialize φ M = differential u v a) (h₄ : φ y = x.val)
    (h₅ : H.map φ = poles P x.val • (deriv L a * (L a)⁻¹)) :
    (∀ γ : Path x x, HasDerivAt (framedReturn (system u v) γ L) 0 a) ↔
      ∀ s i, φ (equations d l D N M y H s i) = 0 := by
  rw [← framed_iff_derivative (fun _ h => system_analytic hu hv hD h) hl hd x,← h₄]
  exact framed_iff_equations φ _ _ _ _ _ (h₁.trans hD) (h₄.symm ▸ x.property) (by rw [hc]) (h₄.symm ▸ h₅) hs
    (h₂.symm ▸ system_clears hD) (h₃.symm ▸ differential_clears hu hv hD)
    (h₂.symm ▸ profile_assemble (v a)) (h₃.symm ▸ differential_profile u v a)

end Family

end Infinitesimal
end
end ZilberPink.Fuchsian
