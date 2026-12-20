import ZilberPink.InfinitesimalStratum
import ZilberPink.InfinitesimalSpecialization

/-!
# The rank of the monodromy differential under specialization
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

variable {n : ℕ}

def jacobian (g : Vec n → Space d l) (a : Vec n) := LinearMap.toMatrix' (fderiv ℂ g a).toLinearMap

def kernelMatrix (v : Parameters d l → K) (J : Matrix (Slots d l) (Fin n) K) :=
  (polynomialChart d l).map (MvPolynomial.eval₂Hom (Int.castRingHom K) v) * J

theorem lift_equations {v : Parameters d l → K} {w : Space d l} {x : ℂ} (hv : φ ∘ v = point w x) :
    ((polynomialChart d l).map (MvPolynomial.eval₂Hom (Int.castRingHom K) v)).map φ =
      linearEquations w x := by
  have he : φ.comp (MvPolynomial.eval₂Hom (Int.castRingHom K) v) = atPoint w x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [atPoint]
    intro j
    simpa [atPoint] using congrFun hv j
  exact Matrix.ext fun i j => DFunLike.congr_fun he _

theorem lift_kernel {g : Vec n → Space d l} {a : Vec n} {x : ℂ} {v : Parameters d l → K}
    {J : Matrix (Slots d l) (Fin n) K} (hv : φ ∘ v = point (g a) x) (hj : J.map φ = jacobian g a) :
    ((kernelMatrix v J).map φ).mulVecLin = tangentMap g x a := by
  rw [kernelMatrix,Matrix.map_mul,lift_equations φ hv,hj,Matrix.mulVecLin_mul,tangentMap]
  congr 1
  apply LinearMap.ext
  intro u
  exact LinearMap.toMatrix'_mulVec _ u

theorem rank_specialization {ψ : K →+* ℂ} (h : Specializes φ ψ) {g : Vec n → Space d l}
    {a b : Vec n} {x : ℂ} {v : Parameters d l → K} {J : Matrix (Slots d l) (Fin n) K}
    (hv : φ ∘ v = point (g a) x) (hv' : ψ ∘ v = point (g b) x)
    (hj : J.map φ = jacobian g a) (hj' : J.map ψ = jacobian g b) :
    Module.finrank ℂ (tangentMap g x b).range ≤ Module.finrank ℂ (tangentMap g x a).range := by
  rw [← lift_kernel φ hv hj,← lift_kernel ψ hv' hj']
  exact h.rank (kernelMatrix v J)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
