import ZilberPink.GaugeFamilyOperator
import ZilberPink.FirstMonodromyComparison
import ZilberPink.FirstMonodromyBetti
import ZilberPink.HiggsScalarFiltered

/-!
# An arithmetic realization supplies a meromorphic comparison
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

namespace Filtered

namespace GaugeFamily

variable {V : Variation (AffineLine.model P) r} {N Q : PolMat r}

/-- Only the coefficients of the target equation are algebraic. -/
def HasGauge (P : Finset ℂ) (A : ℂ → Mat r) (x : ℂ) :=
  ∃ (B : ℂ → Mat r) (Z T : PolMat r) (b e : ℕ), AnalyticOnNhd ℂ B (punctured P) ∧
    (∀ i j a, IsAlgebraic ℚ ((Z i j).coeff a)) ∧ Clears P b Z B ∧
    Horizontal P A B (overPoles P e T) ∧ (overPoles P e T x).det ≠ 0

theorem of_entries (h : ∀ z ∉ P, ∀ i j, F z i j = (Q i j).eval z / poles P z ^ e) : Clears P e Q F := by
  intro z hz
  ext i j
  change (Q i j).eval z = poles P z ^ e * F z i j
  rw [h z hz,mul_div_cancel₀ _ (pow_ne_zero _ ((poles_ne_zero P z).mpr hz))]

theorem of_arithmetic (R : Realization V A) (ha : Clears P 1 N A) (hl : LogarithmicEnds P A)
    (h : ArithmeticConnection V) (x : punctured P) : HasGauge P A x.val := by
  obtain ⟨B,⟨b,Z,hZ,hb⟩,hl',⟨U⟩⟩ := h
  let y := AffineLine.of x.val x.property
  have hR : AnalyticOnNhd ℂ A (punctured P) := fun _ hz => R.analytic_connection hz
  have hU : AnalyticOnNhd ℂ B (punctured P) := fun _ hz => U.analytic_connection hz
  obtain ⟨S,_,hS⟩ := exists_generating_loops P x
  have h₁ : (R.C y x.val).det ≠ 0 := R.det y
  have h₂ : (U.C y x.val).det ≠ 0 := U.det y
  obtain ⟨G,hG,_,hd,⟨e,T,he⟩,_⟩ := (hS.return_eq_iff_regular hR hU hl hl' h₁ h₂).mp
    (fun γ _ => (R.returnMatrix_eq_betti γ).trans (U.returnMatrix_eq_betti γ).symm)
  have hz := of_entries hb
  have ht := of_entries he
  refine ⟨B,Z,T,b,e,hU,hZ,hz,?_,?_⟩
  · exact (gauge_iff ha hz (clears_overPoles P e T)).mpr ((gauge_iff ha hz ht).mp hG)
  rw [← ht.eq x.property]
  exact hd _ x.property

end GaugeFamily

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
