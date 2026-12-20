import ZilberPink.RealizedFamilyReturns
import ZilberPink.RealizedFamilyVariation
import ZilberPink.BoundaryFamilyCentral
import ZilberPink.FlatFormPresentation

/-!
# A criterion for polarized integral realization of the given filtered system
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace RealizedFamily

open PathCover AffineLine Infinitesimal BoundaryFamily Matrix
variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {L : Mat r} {x : punctured P}
    {Γ : Subgroup (RationalChange r)} {Q : Matrix (Fin r) (Fin r) ℚ}
    {a : Fin r → ℤ} {w : ℤ} {B : ℂ → Mat r}

open PlaneVariation PlaneFlag Equations

def EveryPolar (P : Finset ℂ) (A B : ℂ → Mat r) (x : ℂ) (L : Mat r)
    (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :=
  ∀ z M, Reach (punctured P) A x L z M → M⁻¹ * B z ∈ polarizedFrames w a Q

/-- Realization as an integral variation with the specified filtration
and the specified polarization and frame at the ordinary point. -/
def PolarizedRealization (P : Finset ℂ) (A B : ℂ → Mat r) (x : ℂ) (L : Mat r)
    (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :=
  ∃ (hx : x ∉ P) (V : Variation (model P) r) (R : Realization V A),
    V.weight = w ∧ V.label = a ∧ V.Q (of x hx) = Q ∧ R.C (of x hx) x = L ∧ FlatForm.Adapted R B

theorem PolarizedRealization.polar {t : ℂ} (h : PolarizedRealization P A B t L w a Q) (hB : ∀ z ∉ P, (B z).det ≠ 0) :
    EveryPolar P A B t L w a Q := by
  obtain ⟨ht,V,R,rfl,rfl,rfl,rfl,hR⟩ := h
  intro z M h
  have hz : z ∉ P := h.choose_spec.choose
  exact central_polar (x := ⟨t,ht⟩) hR hz (hB _ hz) h

theorem PositiveSystem.install (H : PositiveSystem A B x L Γ w a Q) : PolarizedRealization P A B x.val L w a Q :=
  ⟨x.property,H.variation,H.realization,rfl,rfl,rfl,H.marked,H.adapted⟩

variable {V : Variation (model P) r} {P' : Finset ℂ} {S : Set (Path x x)} {U T : PolMat r} {e : ℕ}

/-- The matching hypothesis refers only to a finite set of loops
when S is finite. Positivity tests the entire punctured line. -/
theorem Matches.criterion (h : Matches V x S A L) (hS : MovingTests P' x S) (hL : L.det ≠ 0)
    (hA : AnalyticOnNhd ℂ A (punctured P')) (hf : FilteredData P' V.label V.weight A e U T) :
    PolarizedRealization P' A (evaluate T) x.val L V.weight V.label (form V x) ↔
      EveryPolar P' A (evaluate T) x.val L V.weight V.label (form V x) := by
  let y : punctured P' := ⟨x.val,hS.mark⟩
  refine ⟨fun h => h.polar (fun z _ => hf.basis z),fun hp => ?_⟩
  have H : PositiveSystem A (evaluate T) y L (group V x) V.weight V.label (form V x) :=
    ⟨hA,fun t _ => frobenius_analytic (analytic_evaluate T t),fun z _ => hf.basis z,hf.drop,hL,
      h.returns hS hA hL,group_integral V x,group_isometry V x,hp⟩
  exact H.install

end RealizedFamily
end
end ZilberPink.Fuchsian
