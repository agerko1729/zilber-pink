import ZilberPink.FreeMarkingPresentation
import ZilberPink.InfinitesimalPresentation

/-!
# The monodromy leaves of an integral variation with a free frame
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

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

variable {b : ℕ} {W : Space d l} {U : Fin l → ℂ} {y : Vec b} {L : Mat r}

variable (V : Variation (AffineLine.model P) r)

/-- A single change of frame conjugates every return to the integral
Betti representation. The separation test at nearby presentations
has no algebraicity condition on the frame. -/
theorem variation_free_leaves (x : punctured P) (hx : IsAlgebraic ℚ x.val) (extra : Vec b) :
    ∃ (d : Fin r → ℤ) (W : Space d P.card) (R : Realization V (fun t => system d P.card (W,t)))
      (L N : Mat r) (n : ℕ) (D : Specialization.Chart (pack (payload W (numbered P) extra) L) n),
      L.det ≠ 0 ∧ N.det ≠ 0 ∧ R.C (AffineLine.of x.val x.property) x.val * N = L ∧
      D.Regular ∧ Saturated (markingSlots _ r) (pack (payload W (numbered P) extra) L) ∧
      (∀ γ : Path x x, returnMatrix (fun t => system d P.card (W,t)) γ L =
        N⁻¹ * V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ)) * N) ∧
      MarkedChart D (payloadSystem d P.card b) (payloadPoles d P.card b) x := by
  obtain ⟨d,W,R,hs,hn,hf⟩ := exists_presentation V x
  obtain ⟨L,n,D,hL,hD,hI,ht⟩ := free_presentation W hs hn x hx extra
  let J := R.C (AffineLine.of x.val x.property) x.val
  have hJ : J.det ≠ 0 := R.det (AffineLine.of x.val x.property)
  let N := J⁻¹ * L
  have he : J * N = L := mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hJ)
  have hN : N.det ≠ 0 := fun hh => hL (by rw [← he,det_mul,hh,mul_zero])
  refine ⟨d,W,R,L,N,n,D,hL,hN,he,hD,hI,fun γ => ?_,ht⟩
  rw [← he,returnMatrix_mul (fun s => R.analytic_connection (γ s).property) _ _ hN,R.returnMatrix_eq_betti]

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
