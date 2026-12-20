import ZilberPink.FilteredPacketLeaves

/-!
# Isomonodromy with a horizontal form and a transverse isotropic filtration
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

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

variable {b k : ℕ} {W : Space d l} {U : Fin l → ℂ} {Q B : PolMat r} {y : Vec k} {L : Mat r}

/-- Through every given variation there is a chart with a normalized
logarithmic equation, horizontal form and an everywhere invertible
adapted frame. The central monodromy and form are computed in the
same marking. Positivity off the central fiber is a separate problem. -/
theorem variation_leaves (V : Variation (AffineLine.model P) r) (x : punctured P) (hx : IsAlgebraic ℚ x.val)
    (y : Vec k) :
    ∃ (d : Fin r → ℤ) (W : Space d P.card) (R : Realization V (fun t => system d P.card (W,t)))
      (e b : ℕ) (Q B : PolMat r) (L N : Mat r) (n : ℕ)
      (D : Specialization.Chart (pack (allData W (numbered P) b Q B y) L) n),
      scalarPart W = polePolynomial P ∧ NormalSplit P (fun t => system d P.card (W,t)) d ∧
      FlatForm.Adapted R (evaluate B) ∧ Clears P e Q (FlatForm.form R) ∧ Profile 0 b Q ∧ Profile 0 b B ∧
      L.det ≠ 0 ∧ N.det ≠ 0 ∧ R.C (AffineLine.of x.val x.property) x.val * N = L ∧
      D.Regular ∧ Saturated (markingSlots _ r) (pack (allData W (numbered P) b Q B y) L) ∧
      (∀ γ : Path x x, returnMatrix (fun t => system d P.card (W,t)) γ L =
        N⁻¹ * V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ)) * N) ∧
      L.transpose * overPoles P e Q x.val * L = N.transpose * FlatForm.Q V (AffineLine.of x.val x.property) * N ∧
      LeafChart D (primary d P.card b k) (universalQ d P.card b k) (universalB d P.card b k)
        (polesOf d P.card b k) V.label V.weight e x := by
  obtain ⟨d,W,R,e,Q,B,hs,hn,hf,hq,h⟩ := filtered_presentation V x
  obtain ⟨b,hQ,hB⟩ := common_bound Q B
  obtain ⟨L,hL,hI⟩ := exists_free_mark (allData W (numbered P) b Q B y) r
  obtain ⟨n,D,hD⟩ := Specialization.exists_regular_chart (pack (allData W (numbered P) b Q B y) L)
  let J := R.C (AffineLine.of x.val x.property) x.val
  have hJ : J.det ≠ 0 := R.det (AffineLine.of x.val x.property)
  let N := J⁻¹ * L
  have he : J * N = L := mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hJ)
  have hN : N.det ≠ 0 := fun hh => hL (by rw [← he,det_mul,hh,mul_zero])
  refine ⟨d,W,R,e,b,Q,B,L,N,n,D,hs,hn,hf,hq,hQ,hB,hL,hN,he,hD,hI,fun γ => ?_,?_,
    packet_leaves D hD hI hQ hB hL hs hn h hx⟩
  · rw [← he,returnMatrix_mul (fun s => R.analytic_connection (γ s).property) _ _ hN,R.returnMatrix_eq_betti]
  rw [← he,← hq.eq x.property,← FlatForm.recovered R x.property,transpose_mul]
  simp only [mul_assoc,J]

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
