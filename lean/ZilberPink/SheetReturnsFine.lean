import ZilberPink.SheetReturnsCoarse
import ZilberPink.DiskAdelicReturns

/-!
# Fine returns to every sheet under normalized adelic specialization
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns

theorem disk_returns_on_covering (hA : Adelic.RationalSpecialization) (N : MaximalSystem L u x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hg : Gap L u g x) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, ∀ κ > g,
      ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∃ D : ℕ → ℕ, Subpower L D u ∧ ∀ᶠ a in (L : Filter ℕ),
        ∃ (F : N.FineSheet a j (fineRadius u κ a)) (J : CoeffField) (_ : NumberField J),
          Gaussian.field ≤ J ∧ Module.finrank ℚ J ≤ D a ∧ (D a:ℝ) ≤ fineScale u δ a ∧
          ∀ (q : ℕ) (E : CoeffField) [NumberField E], J ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
            ∀ (π : Fin n → Fin q) (P : PrimeChart.Spec q) (b : ℕ) (C : CoordinateCover π b)
              (hb : Set.MapsTo F.lift (ball (x a ∘ j) (fineRadius u κ a)) C.base), C.Presented E P →
              (∀ v ∈ PrimeChart.locus P, v ∘ π ∈ PrimeChart.locus (N.prime a)) →
              ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i₀ : F.labels C hb,
                F.DiskSaving E (F.sheets C hb) π (ball (x a ∘ j) (fineRadius u κ a) ∩ principal p)
                  b (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀ := by
  obtain ⟨j,hj,hF⟩ := N.independent_fine_sheets hu hm hg
  refine ⟨j,fun κ hκ => ?_⟩
  obtain ⟨ε,δ,he,hd,D,hD,h⟩ := N.disk_returns_of_specialization hA hu hm hj hκ
  refine ⟨ε,δ,he,hd,D,hD,?_⟩
  filter_upwards [hF _ hκ,h] with a hF h
  obtain ⟨F⟩ := hF
  obtain ⟨J,hJ,hi,hd',hd'',hh⟩ := h
  refine ⟨F,J,hJ,hi,hd',hd'',fun q E _ hE hdeg π P b C hb hc hm p hp i => ?_⟩
  let U := ball (x a ∘ j) (fineRadius u κ a) ∩ principal p
  obtain ⟨W,hW⟩ := F.of_covering C hb hc hm (U:=U) Set.inter_subset_left
  have := (F.finite_labels C hb).2.1
  exact hh F p hp q E hE hdeg _ _ W π P b hW i

end
end ZilberPink.Precision.Locus.MaximalSystem
