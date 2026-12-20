import ZilberPink.InfinitesimalPresentation
import ZilberPink.FlagDegreeAdapted
import ZilberPink.FlatFormIsotropy

/-!
# A normalized presentation with a regular polarization and a polynomial adapted frame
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

structure FilteredData (P : Finset ℂ) (a : Fin r → ℤ) (w : ℤ) (A : ℂ → Mat r) (e : ℕ)
    (Q B : PolMat r) : Prop where
  basis : ∀ t, (evaluate B t).det ≠ 0
  horizontal : Horizontal P A (FlatForm.dual A) (overPoles P e Q)
  drop : ∀ t ∉ P, ∀ i j, a i < a j - 1 →
    ((evaluate B t)⁻¹ * (deriv (evaluate B) t - A t * evaluate B t)) i j = 0
  orthogonal : ∀ t ∉ P, ∀ i j, w < a i + a j →
    ((evaluate B t).transpose * overPoles P e Q t * evaluate B t) i j = 0

variable {V : Variation (AffineLine.model P) r} {B : PolMat r}

theorem exists_filtered_data (R : Realization V A) (hn : NormalSplit P A d)
    (hB : ∀ t, (evaluate B t).det ≠ 0) (ha : FlatForm.Adapted R (evaluate B)) :
    ∃ e Q, Clears P e Q (FlatForm.form R) ∧ FilteredData P V.label V.weight A e Q B := by
  obtain ⟨e,Q,hQ⟩ := FlatForm.regular R hn.fitted
  have hc : Clears P e Q (FlatForm.form R) := by
    intro z hz
    ext i j
    change (Q i j).eval z = poles P z ^ e * FlatForm.form R z i j
    rw [hQ _ hz,mul_div_cancel₀ _ (pow_ne_zero _ ((poles_ne_zero _ _).mpr hz))]
  refine ⟨e,Q,hc,hB,?_,fun t ht i j hij => ha.drop ht (frobenius_analytic (analytic_evaluate B t)) (hB t) hij,?_⟩
  · intro t ht
    have he : overPoles P e Q =ᶠ[𝓝 t] FlatForm.form R :=
      (P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht).mono fun _ hz => (hc.eq hz).symm
    rw [← hc.eq ht]
    exact (FlatForm.horizontal R t ht).congr_of_eventuallyEq he
  intro t ht i j hij
  rw [← hc.eq ht]
  exact ha.isotropic ht hij

theorem filtered_presentation (V : Variation (AffineLine.model P) r) (x : punctured P) :
    ∃ (d : Fin r → ℤ) (w : Space d P.card) (R : Realization V (fun t => system d P.card (w,t)))
      (e : ℕ) (Q B : PolMat r),
      scalarPart w = polePolynomial P ∧ NormalSplit P (fun t => system d P.card (w,t)) d ∧
      FlatForm.Adapted R (evaluate B) ∧ Clears P e Q (FlatForm.form R) ∧
      FilteredData P V.label V.weight (fun t => system d P.card (w,t)) e Q B := by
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
  obtain ⟨B,_,hB⟩ := FlagDegree.bounded_matches D
  have h₁ : FlatForm.Adapted T (evaluate B) := by
    intro z p
    exact (G.filtration z p).trans (hB.steps _ (AffineLine.coord_notMem z) p).symm
  have h₂ := normal_congr hd ha
  obtain ⟨e,Q,hq,h₃⟩ := exists_filtered_data T h₂ hB.basis h₁
  exact ⟨_,w,T,e,Q,B,hs,h₂,h₁,hq,h₃⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
