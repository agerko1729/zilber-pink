import ZilberPink.InfinitesimalVelocity
import ZilberPink.InfinitesimalKernel

/-!
# The velocity kernel in the full polynomial and frame coordinates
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

def direction (u : ℂ → Scalar (l+1)) (v : ℂ → Columns d ((l:ℤ)-1) → ℂ) (L : ℂ → Mat r) (a : ℂ) :
    Slots d l → ℂ :=
  Sum.elim (speed u a) (Sum.elim (speed v a) fun k => deriv L a k.1 k.2)

/-- The entries of the kernel matrix belong to the same ring as
the original coefficients, the mark and the inverse frame. The
matrix is independent of the deformation. -/
theorem monodromy_iff_chart {K : Type} [CommRing K] (φ : K →+* ℂ) (D : Polynomial K) (N : PM r K)
    (y : K) (U : Matrix (Fin r) (Fin r) K) (x : punctured P)
    (hu : RegularAt u a) (hv : RegularAt v a) (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0)
    (hD : poly (u a) = polePolynomial P) (hc : P.card = l) (hs : NormalSplit P (fun t => system u v (a,t)) d)
    (h₁ : D.map φ = poly (u a)) (h₂ : specialize φ N = assemble d (l-1) (v a))
    (h₃ : φ y = x.val) (h₄ : U.map φ = (L a)⁻¹) :
    (∀ γ : Path x x, HasDerivAt (framedReturn (system u v) γ L) 0 a) ↔
      direction u v L a ∈ ((chart d l D N y U).map φ).mulVecLin.ker := by
  let w := direction u v L a
  have hM : ∑ k, w k • specialize φ (velocity D N (Pi.single k 1)) = differential u v a := by
    rw [velocity_sum,h₁,h₂]
    rfl
  have hH : ∑ k, w k • (initial D y U (Pi.single k 1)).map φ = poles P x.val • (deriv L a * (L a)⁻¹) := by
    rw [initial_sum,h₁,h₃,h₄,initial,hD,eval_polePolynomial]
    rfl
  exact monodromy_iff_kernel φ D N y _ _ x h₃ (by rw [hc]) (h₁.trans hD)
    (fun _ h => system_analytic hu hv hD h) hl hd hs (h₂.symm ▸ system_clears hD)
    (differential_clears hu hv hD) (h₂.symm ▸ profile_assemble (v a)) (differential_profile u v a) hM hH

end Family

end Infinitesimal
end
end ZilberPink.Fuchsian
