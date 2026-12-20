import ZilberPink.InfinitesimalSubspace

/-!
# Uniform integral polynomial matrix in the coefficients and inverse frame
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

abbrev Parameters (d : Fin r → ℤ) (l : ℕ) := Option (Slots d l)
abbrev PolyRing (d : Fin r → ℤ) (l : ℕ) := MvPolynomial (Parameters d l) ℤ

def indeterminates (d : Fin r → ℤ) (l : ℕ) (k : Slots d l) : PolyRing d l := MvPolynomial.X (some k)

def polynomialChart (d : Fin r → ℤ) (l : ℕ) : Matrix (Tests d l) (Slots d l) (PolyRing d l) :=
  let z := indeterminates d l
  chart d l (scalarPart z) (matrixPart z) (MvPolynomial.X none) (framePart z)

/-- The base variables use entries of the inverse frame. The tangent
variables are velocities of the original frame. -/
def point (w : Space d l) (x : ℂ) : Parameters d l → ℂ
  | none => x
  | some (.inr (.inr (i,j))) => (framePart w)⁻¹ i j
  | some k => w k

def atPoint (w : Space d l) (x : ℂ) : PolyRing d l →+* ℂ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (point w x)

def linearEquations (w : Space d l) (x : ℂ) := (polynomialChart d l).map (atPoint w x)

variable (w : Space d l) (x : punctured P) {S : Set (Path x x)} [Fintype S]

theorem kernel_polynomial (hS : LoopTests P x S) (hd : (framePart w).det ≠ 0)
    (hD : scalarPart w = polePolynomial P) (hc : P.card = l)
    (hs : NormalSplit P (fun t => system d l (w,t)) d) :
    (fderiv ℂ (loopTuple S (system d l) framePart) w).toLinearMap.ker =
      (linearEquations w x.val).mulVecLin.ker := by
  let φ := atPoint w x.val
  let z := indeterminates d l
  have hf (j : Parameters d l) : φ (MvPolynomial.X j) = point w x.val j := MvPolynomial.eval₂_X ..
  have h₁ : (scalarPart z).map φ = scalarPart w := by
    rw [map_scalarPart]
    unfold scalarPart
    exact Finset.sum_congr rfl fun i _ => congrArg (Polynomial.monomial i.val) (hf (some (.inl i)))
  have h₂ : specialize φ (matrixPart z) = matrixPart w := by
    rw [map_matrixPart]
    unfold matrixPart
    exact congrArg build (funext fun i => hf (some (.inr (.inl i))))
  have h₃ : φ (MvPolynomial.X none) = x.val := hf none
  have h₄ : (framePart z).map φ = (framePart w)⁻¹ := Matrix.ext fun i j => hf (some (.inr (.inr (i,j))))
  exact kernel_eq φ _ _ _ _ hS hd hD hc hs h₁ h₂ h₃ h₄

theorem exists_polynomial_kernel (hd : (framePart w).det ≠ 0)
    (hD : scalarPart w = polePolynomial P) (hc : P.card = l)
    (hs : NormalSplit P (fun t => system d l (w,t)) d) :
    ∃ (S : Set (Path x x)) (_ : Fintype S), LoopTests P x S ∧
      AnalyticAt ℂ (loopTuple S (system d l) framePart) w ∧
      (fderiv ℂ (loopTuple S (system d l) framePart) w).toLinearMap.ker =
        (linearEquations w x.val).mulVecLin.ker := by
  obtain ⟨T,hT,ht⟩ := exists_finite_tests P x
  letI := hT.fintype
  exact ⟨T,inferInstance,ht,analytic_loopTuple (fun _ h => analytic_system hD h) (analytic_frame w) hd,
    kernel_polynomial w x ht hd hD hc hs⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
