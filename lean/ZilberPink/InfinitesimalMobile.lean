import ZilberPink.InfinitesimalIntegral
import ZilberPink.FirstMonodromyMoving

/-!
# The differential is computed by the same loops and matrix on nearby split fibers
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

variable {P' : Finset ℂ} (w : Space d l) {x : punctured P} {S : Set (Path x x)} [Fintype S]

theorem moving_kernel (hS : MovingTests P' x S) (hd : (framePart w).det ≠ 0)
    (hD : scalarPart w = polePolynomial P') (hc : P'.card = l)
    (hs : NormalSplit P' (fun t => system d l (w,t)) d) :
    (fderiv ℂ (loopTuple S (system d l) framePart) w).toLinearMap.ker =
      (linearEquations w x.val).mulVecLin.ker := by
  let y : punctured P' := ⟨x.val,hS.mark⟩
  obtain ⟨T,hT,ht⟩ := exists_finite_tests P' y
  letI := hT.fintype
  have ha (t : ℂ) (hp : t ∉ P') := analytic_system hD hp
  have he := kernel_polynomial w y ht hd hD hc hs
  ext v
  exact (hS.kernel ha (analytic_frame w) hd v).trans
    ((ht.kernel ha (analytic_frame w) hd v).symm.trans (by rw [he]))

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {g : Z → Space d l} {a : Z}

def tangentMap (g : Z → Space d l) (x : ℂ) (a : Z) :=
  (linearEquations (g a) x).mulVecLin.comp (fderiv ℂ g a).toLinearMap

theorem moving_pullback (hS : MovingTests P' x S) (hg : AnalyticAt ℂ g a)
    (hd : (framePart (g a)).det ≠ 0) (hD : scalarPart (g a) = polePolynomial P') (hc : P'.card = l)
    (hs : NormalSplit P' (fun t => system d l (g a,t)) d) :
    let H := loopTuple S (system d l) framePart ∘ g
    AnalyticAt ℂ H a ∧ (fderiv ℂ H a).toLinearMap.ker = (tangentMap g x.val a).ker := by
  have ha := hS.analytic (fun _ h => analytic_system hD h) (analytic_frame (g a)) hd
  refine ⟨ha.comp hg,?_⟩
  have hf' : fderiv ℂ (loopTuple S (system d l) framePart ∘ g) a =
      (fderiv ℂ (loopTuple S (system d l) framePart) (g a)).comp (fderiv ℂ g a) :=
    fderiv_comp a ha.differentiableAt hg.differentiableAt
  rw [hf']
  ext v
  change fderiv ℂ g a v ∈ (fderiv ℂ (loopTuple S (system d l) framePart) (g a)).toLinearMap.ker ↔
    fderiv ℂ g a v ∈ (linearEquations (g a) x.val).mulVecLin.ker
  rw [moving_kernel (g a) hS hd hD hc hs]

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
