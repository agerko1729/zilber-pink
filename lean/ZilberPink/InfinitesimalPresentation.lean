import ZilberPink.InfinitesimalStratum
import ZilberPink.InfinitesimalNormal
import ZilberPink.FirstMonodromyBetti
import ZilberPink.PlaneVariationConnection
import ZilberPink.PlaneComparisonProfile
import ZilberPink.PlaneBracketGauge

/-!
# Coefficients of a normalized presentation in a marked Betti frame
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

def presentation (P : Finset ℂ) (d : Fin r → ℤ) (N : PolMat r) (L : Mat r) : Space d P.card :=
  Sum.elim (fun i => (polePolynomial P).coeff i.val)
    (Sum.elim (coefficients d (P.card-1) N) (fun i => L i.1 i.2))

theorem presentation_scalar (N : PolMat r) (L : Mat r) :
    scalarPart (presentation P d N L) = polePolynomial P := by
  change (∑ i : Fin (P.card+1), Polynomial.monomial i.val ((polePolynomial P).coeff i.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i ((polePolynomial P).coeff i))]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial]
  exact ((polePolynomial P).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (denominator_degree P))).symm

variable (V : Variation (AffineLine.model P) r)

/-- The marked frame of the realization is the one in the coefficient tuple.
It compares *all* returns at the center with integral Betti transport. -/
theorem exists_presentation (x : punctured P) :
    ∃ (d : Fin r → ℤ) (w : Space d P.card) (R : Realization V (fun t => system d P.card (w,t))),
      scalarPart w = polePolynomial P ∧ NormalSplit P (fun t => system d P.card (w,t)) d ∧
        R.C (AffineLine.of x.val x.property) x.val = framePart w := by
  obtain ⟨D⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  let G : PlaneVariation.Global V (line_curve P) := D.frame
  let R := G.realization
  let y := AffineLine.of x.val x.property
  have hd := normalSplit_of_splitting D
  obtain ⟨N,he,hn⟩ := exists_clears hd.fitted
  let w := presentation P D.degree N (R.C y x.val)
  have hs : scalarPart w = polePolynomial P := presentation_scalar _ _
  have hm : matrixPart w = N := hn.assemble_coefficients
  have ha : ∀ t ∉ P, G.connection t = system D.degree P.card (w,t) := by
    intro t ht
    rw [system,hs,hm,eval_polePolynomial]
    simpa only [overPoles,pow_one] using he.eq ht
  let T : Realization V (fun t => system D.degree P.card (w,t)) :=
    ⟨R.C,R.det,fun z => by
      rw [← ha _ (AffineLine.coord_notMem z)]
      exact R.equation z,R.overlap⟩
  exact ⟨_,w,T,hs,normal_congr hd ha,rfl⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
