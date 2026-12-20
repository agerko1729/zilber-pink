import ZilberPink.SpinGlobalTransfer
import ZilberPink.SpinGlobalCoefficients

/-!
# A local criterion for scalar trace rigidity

The criterion works in any logarithmic realization of an
integral variation on a punctured plane. On the normalized
split equation, the corrections produce the polynomial
solutions in the coefficient-derivation criterion.
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Filter Function Matrix Coordinates LogDegree PathCover PlaneVariation ScottMotion
open Equations Equations.Filtered
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {d : Fin r → ℤ} {w : Equations.Space d P.card}
    {A : ℂ → Mat r} {V : Variation (AffineLine.model P) r}

theorem arithVel_solution_iff_range (C : Realization V (fun t => system d P.card (w,t)))
    (hs : scalarPart w = polePolynomial P) (hn : NormalSplit P (fun t => system d P.card (w,t)) d)
    (δ : ArithmeticDerivation) :
    (∃ F, Solution P (fun t => system d P.card (w,t)) (arithVel δ (fun t => system d P.card (w,t))) F) ↔
      unframedResponse P w (δ ∘ w) ∈ (unframedMatrix P w).mulVecLin.range := by
  have ha := central_clears w hs
  have hb := arithVel_clears δ w hs (C.regular_of_logarithmicEnds hn.fitted.logarithmicEnds)
  rw [← polynomial_iff_in_range]
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨Q,he,hq⟩ := h.numerator hn ((velocity_profile w (δ ∘ w)).forcing hb)
    have hQ : Clears P 1 Q F := fun t ht => by rw [pow_one,he t ht]
    exact ⟨Q,hq,(equation_iff ha hb hQ).mp h⟩
  rintro ⟨Q,_,he⟩
  exact ⟨_,(equation_iff ha hb (clears_overPoles P 1 Q)).mpr he⟩

theorem omitsDisks_iff_solutions (C : Realization V A) (ha : LogarithmicEnds P A) (x : punctured P) :
    OmitsDisks V x ↔ ∀ δ : ArithmeticDerivation, ∃ F, Solution P A (arithVel δ A) F := by
  obtain ⟨d,v,D,_,_,_,hs,hn,_⟩ := Equations.filtered_presentation V x
  have hd := hn.fitted.logarithmicEnds
  rw [omitsDisks_iff_spectra D hd (analytic_image hn),integral_iff_derivations D hs hn]
  constructor
  · intro h δ
    obtain ⟨F,hF⟩ := (arithVel_solution_iff_range D hs hn δ).mpr (h δ)
    exact transfer_solution δ D C hd ha hF
  intro h δ
  obtain ⟨F,hF⟩ := h δ
  exact (arithVel_solution_iff_range D hs hn δ).mp (transfer_solution δ C D ha hd hF)

theorem omitsDisks_iff_localCorrections (C : Realization V A) (ha : LogarithmicEnds P A) (x : punctured P) :
    OmitsDisks V x ↔ ∀ δ : ArithmeticDerivation, LocalCorrections P A (arithVel δ A) :=
  (omitsDisks_iff_solutions C ha x).trans (forall_congr' fun δ => (localCorrections_iff_solution δ C ha).symm)

theorem omitsDisks_of_localCorrections (C : Realization V A) (ha : LogarithmicEnds P A)
    (h : ∀ δ : ArithmeticDerivation, LocalCorrections P A (arithVel δ A)) (x : punctured P) :
    OmitsDisks V x :=
  (omitsDisks_iff_localCorrections C ha x).mpr h

end
end ZilberPink.Fuchsian.Infinitesimal
