import ZilberPink.OrbitLineConstants
import ZilberPink.OrbitLineReturns

/-!
# Strict returns without a height-specialization assumption

This result applies in arbitrary ambient dimension when the
maximal low system has at most one independent coordinate.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns

theorem disk_returns_small (N : MaximalSystem L u x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hg : Gap L u g x) (hd : dimension N.s ≤ 1) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, IndependentResidue L u g (fun a => x a ∘ j) ∧
      ∀ κ > g, ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ),
        Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
        ∀ (F : N.FineSheet a j (fineRadius u κ a)) (q : ℕ) (E : CoeffField) [NumberField E], Gaussian.field ≤ E →
          (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
          ∀ (π : Fin n → Fin q) (P : PrimeChart.Spec q) (b : ℕ) (C : CoordinateCover π b)
            (hb : Set.MapsTo F.lift (ball (x a ∘ j) (fineRadius u κ a)) C.base),
              C.OverField E P → C.base ⊆ PrimeChart.locus (N.prime a) →
              ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i₀ : F.labels C hb,
                F.DiskSaving E (F.sheets C hb) π (ball (x a ∘ j) (fineRadius u κ a) ∩ principal p)
                  b (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀ := by
  obtain ⟨j,hj,hF⟩ := N.independent_fine_sheets hu hm hg
  refine ⟨j,hj,fun κ hk => ?_⟩
  rcases (show dimension N.s = 0 ∨ dimension N.s = 1 by omega) with hd|hd
  · obtain ⟨ε,δ,he,hh,h⟩ := N.disk_returns_zero hu hm hj hk hd
    refine ⟨ε,δ,he,hh,?_⟩
    filter_upwards [h,hF κ hk] with a h hF
    exact ⟨hF,fun F q E _ hE hdeg π P b C hb hC hbase p hp =>
      h F q E hE hdeg π P b C hb hC hbase _ (depth_nonempty _ (fineScale u κ a) hp)⟩
  obtain ⟨ε,δ,he,hh,h⟩ := N.disk_returns_line hu hm hj hk hd
  refine ⟨ε,δ,he,hh,?_⟩
  filter_upwards [h,hF κ hk] with a h hF
  exact ⟨hF,fun F q E _ hE hdeg π P b C hb hC hbase p hp =>
    h F q E hE hdeg π P b C hb hC hbase _ (cofinite_principal hd p hp)⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
