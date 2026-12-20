import ZilberPink.MotionNormalizedIntegral
import ZilberPink.EllipticMotionRegular
import ZilberPink.ModularDescentIsometry

/-!
# One countable set of ordinary traces suffices over all conjugate planes
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

open ScottMotion ConjugateReturn Equations Equations.Filtered
variable {r : ℕ} {V : Variation (AffineLine.model P) r} {A : ℂ → Mat r}

theorem det_square (C : Realization V A) (hA : LogarithmicEnds P A) (hx : x ∉ P)
    {Q : Finset ℂ} (hQ : P.image σ ⊆ Q) {y : punctured Q} (hy : σ x = y.val)
    {M : Mat r} (hd : M.det ≠ 0) (γ : Path y y) :
    (returnMatrix (conjugate σ A) γ M).det^2 = 1 := by
  have h := FlatForm.horizontal C
  have hf := h.conjugate_moving (h.regular_of_logarithmicEnds hA (FlatForm.dual_ends hA)) σ hQ
  rw [FlatForm.conjugate_dual] at hf
  have ha : AnalyticOnNhd ℂ (conjugate σ A) (punctured Q) :=
    fun t ht => analytic_conjugates (C.regular_of_logarithmicEnds hA) σ t (fun h => ht (hQ h))
  apply FlatForm.return_det_sq ha hf _ hd γ
  rw [←hy,conjugate_apply,← RingHom.map_det]
  exact (map_ne_zero σ).mpr (FlatForm.form_det C hx)

theorem omits_of_countable (C : Realization V A) (hA : LogarithmicEnds P A)
    {K : Set ℂ} (hK : K.Countable)
    (h : ∀ (τ : ArithmeticAut) (y : punctured (P.image τ)),
      spectrumAt (P.image τ) y.val (conjugate τ A) ⊆ K) (w : punctured P) : OmitsDisks V w := by
  apply CountableTraces.omitsDisks
  intro B d D hn γ
  refine ⟨K,hK,fun τ y e _ _ _ => h τ y ?_⟩
  rw [conjugate_spectrum_eq C D hA hn.fitted.logarithmicEnds τ
    (analytic_conjugates (C.regular_of_logarithmicEnds hA) τ) (analytic_image hn τ) y,←moved_spectrum D hn τ e]
  exact mem_range_self _
end EllipticMotion
end
end ZilberPink.Fuchsian
