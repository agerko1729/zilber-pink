import ZilberPink.DiskAdelicSpecialization
import ZilberPink.DiskFineReturns

/-!
# The fine return estimate from normalized adelic specialization
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

theorem disk_returns_of_specialization (hA : Adelic.RationalSpecialization) (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∃ D : ℕ → ℕ, Subpower L D u ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ (J : CoeffField) (_ : NumberField J), Gaussian.field ≤ J ∧ Module.finrank ℚ J ≤ D a ∧
      (D a:ℝ) ≤ fineScale u δ a ∧
      ∀ (F : N.FineSheet a j (fineRadius u κ a)) (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 →
        let U := ball (x a ∘ j) (fineRadius u κ a) ∩ principal p
        ∀ (q : ℕ) (E : CoeffField) [NumberField E], J ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
          ∀ (ι : Type) [Finite ι] (T W : ι → Set (Vec q)) (π : Fin n → Fin q) (P : PrimeChart.Spec q) (b : ℕ),
            F.Cover E P π U T W b →
            ∀ i₀, F.DiskSaving E T π U b (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀ := by
  obtain ⟨ε,δ,he,hd,D,hD,hh⟩ := N.disk_returns_of_heightSampling hu hm hj hκ
  refine ⟨ε,δ,he,hd,D,hD,?_⟩
  filter_upwards [hh] with a ha
  obtain ⟨J,hJ,h₁,h₂,h₃,h₄⟩ := ha
  refine ⟨J,hJ,h₁,h₂,h₃,?_⟩
  intro F p hp
  dsimp only
  intro q E fE hE hE' ι fι T W π P b hs i₀
  exact h₄ F p hp q E hE hE' ι T W π P b hs (hA.heightSampling E P (π ∘ j)) i₀

end
end ZilberPink.Precision.Locus.MaximalSystem
