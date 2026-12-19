import ZilberPink.PointSectorDefect
import ZilberPink.PointSectorReference

/-!
# Sector jet tests at scales controlled by chart cost

At these scales the defect comparison contradicts
optimality without a volume bound on the projected
component. Reference heights can come from nearby
arithmetic points.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


def HasChartSectorJets (I : Ultrafilter ℕ) (Z : ℕ → Subvariety X) : Prop :=
  ∃ (u : ℕ → ℕ) (g : ℝ) (e : ℕ), 0 ≤ g ∧ (∀ a, M.chartCost (Z a) ≤ u a) ∧
    (∀ᶠ a in (I : Filter ℕ), u a ≤ (M.chartCost (Z a))^e) ∧
    ∃ E : V.SectorJetData I u g Z, E.Tested ∧ (E.NearbyReferenceBounds ∨ E.NearArithmeticSector)

variable {V} {I : Ultrafilter ℕ} {Z : ℕ → Subvariety X} {A : Set X}

theorem no_chartSectorJets_of_optimal (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hh : V.HasPointHeightWitnesses A)
    (hi : (I : Filter ℕ) ≤ atTop) (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hc : ∀ a, a+2 ≤ M.chartCost (Z a)) : ¬ V.HasChartSectorJets I Z := by
  rintro ⟨u,g,e,hg,hl,h,E,hj,hr⟩
  have hu : Tendsto u (I : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun a => (Nat.le_add_right a 2).trans ((hc a).trans (hl a))) (tendsto_id.mono_left hi)
  have hR : E.NearbyReferenceBounds := hr.elim id (fun h => E.nearby_of_arithmetic_sector ⟨hg,hu⟩ h hs hh hz hl)
  obtain ⟨_,hb⟩ := E.optimal_components_nearby ⟨hg,hu⟩ hj hR hM hA (.of_forall hz)
  obtain ⟨a,ha,ha'⟩ := ((hb (e+1)).and h).exists
  have ht := hc a
  exact (ha.trans ha').not_gt (pow_lt_pow_right₀ (show 1 < M.chartCost (Z a) by omega) (by omega))

end
end ZilberPink.Coordinates.Variation
