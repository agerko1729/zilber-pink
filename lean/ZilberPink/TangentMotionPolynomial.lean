import ZilberPink.InfinitesimalIntegral

/-!
# Eliminating the return matrices from the linearized test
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

theorem polynomial_iff_operator (w v : Space d l) (x : punctured P) (hd : (framePart w).det ≠ 0)
    (hD : scalarPart w = polePolynomial P) (hc : P.card = l)
    (hs : NormalSplit P (fun t => system d l (w,t)) d) :
    (linearEquations w x.val).mulVecLin v = 0 ↔ ∃ Q, Profile d P.card Q ∧
      operator P (matrixPart w) Q = velocity (scalarPart w) (matrixPart w) v ∧
      evaluate Q x.val = poles P x.val • (framePart v * (framePart w)⁻¹) := by
  obtain ⟨S,hS,ht⟩ := exists_finite_tests P x
  letI := hS.fintype
  change v ∈ (linearEquations w x.val).mulVecLin.ker ↔ _
  rw [← kernel_polynomial w x ht hd hD hc hs,
    ht.kernel (fun _ h => analytic_system hD h) (analytic_frame w) hd v,derivative_frame]
  exact framed_iff x.property hs (central_clears w hD) (velocity_clears w v hD)
    (by rw [hc];exact velocity_profile w v)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
