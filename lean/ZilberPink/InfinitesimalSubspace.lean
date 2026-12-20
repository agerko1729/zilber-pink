import ZilberPink.InfinitesimalDifferential
import ZilberPink.InfinitesimalKernel
import ZilberPink.FirstMonodromyKernel

/-!
# Equality of the monodromy differential kernel and the algebraic kernel
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

variable (D : Polynomial K) (N : PM r K) (y : K) (U : Matrix (Fin r) (Fin r) K)
    {w : Space d l} {x : punctured P} {S : Set (Path x x)} [Fintype S]

/-- A single matrix over the coefficient ring computes the entire
kernel, for any finite test set of based loops. The denominator
coefficients, connection numerator coefficients and entries of the
marked frame are independent coordinates in the ambient space. -/
theorem kernel_eq (hS : LoopTests P x S) (hd : (framePart w).det ≠ 0)
    (hD : scalarPart w = polePolynomial P) (hc : P.card = l)
    (hs : NormalSplit P (fun t => system d l (w,t)) d)
    (h₁ : D.map φ = scalarPart w) (h₂ : specialize φ N = matrixPart w)
    (h₃ : φ y = x.val) (h₄ : U.map φ = (framePart w)⁻¹) :
    (fderiv ℂ (loopTuple S (system d l) framePart) w).toLinearMap.ker =
      ((chart d l D N y U).map φ).mulVecLin.ker := by
  ext v
  rw [hS.kernel (fun _ h => analytic_system hD h) (analytic_frame w) hd v,derivative_frame]
  have he : ∑ k, v k • specialize φ (velocity D N (Pi.single k 1)) =
      velocity (scalarPart w) (matrixPart w) v := by rw [velocity_sum,h₁,h₂]
  have hh : ∑ k, v k • (initial D y U (Pi.single k 1)).map φ =
      poles P x.val • (framePart v * (framePart w)⁻¹) := by
    rw [initial_sum,h₁,h₃,h₄,initial,hD,eval_polePolynomial]
  exact framed_iff_direction φ D N y _ _ (h₁.trans hD) x.property h₃ (by rw [hc]) hs
    (h₂.symm ▸ central_clears w hD) (velocity_clears w v hD)
    (h₂.symm ▸ matrix_profile w) (velocity_profile w v) he hh

/-- Pulling back by a coefficient map just composes the linear
equations with its Jacobian at the point. -/
theorem kernel_pullback {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {f : Z → Space d l} {a : Z}
    (hf : DifferentiableAt ℂ f a) (he : f a = w) (hS : LoopTests P x S)
    (hd : (framePart w).det ≠ 0) (hD : scalarPart w = polePolynomial P) (hc : P.card = l)
    (hs : NormalSplit P (fun t => system d l (w,t)) d)
    (h₁ : D.map φ = scalarPart w) (h₂ : specialize φ N = matrixPart w)
    (h₃ : φ y = x.val) (h₄ : U.map φ = (framePart w)⁻¹) :
    (fderiv ℂ (loopTuple S (system d l) framePart ∘ f) a).toLinearMap.ker =
      (((chart d l D N y U).map φ).mulVecLin.comp (fderiv ℂ f a).toLinearMap).ker := by
  have ha := (analytic_loopTuple (S := S) (fun _ h => analytic_system hD h) (analytic_frame w) hd).differentiableAt
  have ha' : DifferentiableAt ℂ (loopTuple S (system d l) framePart) (f a) := by rwa [he]
  have hf' : fderiv ℂ (loopTuple S (system d l) framePart ∘ f) a =
      (fderiv ℂ (loopTuple S (system d l) framePart) (f a)).comp (fderiv ℂ f a) :=
    fderiv_comp a ha' hf
  rw [hf',he]
  have hk := kernel_eq φ D N y U hS hd hD hc hs h₁ h₂ h₃ h₄
  ext v
  change fderiv ℂ f a v ∈ (fderiv ℂ (loopTuple S (system d l) framePart) w).toLinearMap.ker ↔
    fderiv ℂ f a v ∈ ((chart d l D N y U).map φ).mulVecLin.ker
  rw [hk]

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
