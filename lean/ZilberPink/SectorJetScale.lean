import ZilberPink.SectorJetReference
import ZilberPink.SectorJetMeasurements
import ZilberPink.MeasuredSectorVolume
import ZilberPink.ABMScale

/-!
# Sector comparison without an affine lift

The volume measurement concerns the projected
arithmetic component. The input and component may
be identified only after the orbit comparison.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


/-- A comparison at a polynomially related precision scale. -/
def HasSectorJets (I : Ultrafilter ℕ) (Z : ℕ → Subvariety X) : Prop :=
  ∃ (u : ℕ → ℕ) (g : ℝ) (e : ℕ), Tendsto u (I : Filter ℕ) atTop ∧ 0 ≤ g ∧ 0 < e ∧
    (∀ᶠ a in (I : Filter ℕ), u a ≤ V.bandScale (Z a)^e) ∧
    ∃ E : V.SectorJetData I u g Z, E.ReferenceBounds ∧ E.Tested ∧ V.HasGenericVolume I u E.B.Y

/-- A sector measurement which suffices for the comparison.
The sector for the upper bound on the reference heights
may differ from the sector used for the lower volume bound. -/
def HasMeasuredSectorJets (I : Ultrafilter ℕ) (Z : ℕ → Subvariety X) : Prop :=
  ∃ (u : ℕ → ℕ) (g : ℝ) (e : ℕ), 0 ≤ g ∧ 0 < e ∧
    (∀ᶠ a in (I : Filter ℕ), V.bandScale (Z a) ≤ u a ∧ u a ≤ V.bandScale (Z a)^e) ∧
    ∃ (E : V.SectorJetData I u g Z) (x : X) (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (j : ℕ) (S : HolomorphicSector M x K j) (m : ℕ),
      E.InSector S m ∧ E.Measured ∧ V.HasSectorVolumeBand I u E.B.Y

variable {V} {I : Ultrafilter ℕ} {Z : ℕ → Subvariety X} {A : Set X}

theorem HasMeasuredSectorJets.sectorJets (h : V.HasMeasuredSectorJets I Z)
    (hs : M.Smooth) (hu : Tendsto (V.bandScale ∘ Z) (I : Filter ℕ) atTop) : V.HasSectorJets I Z := by
  obtain ⟨u,g,e,hg,he,h,E,x,K,tK,cK,j,S,m,hS,hJ,hV⟩ := h
  letI := tK
  letI := cK
  have ht : Tendsto u (I : Filter ℕ) atTop :=
    tendsto_atTop.mpr fun t => ((hu.eventually (eventually_ge_atTop t)).and h).mono fun _ h => h.1.trans h.2.1
  exact ⟨u,g,e,ht,hg,he,h.mono fun _ h => h.2,E,E.reference_of_sector ⟨hg,ht⟩ hs hS (h.mono fun _ h => h.1),
    E.tested_of_measured hJ,hV.genericVolume hs⟩

theorem no_sectorJets_of_optimal (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hi : (I : Filter ℕ) ≤ atTop)
    (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A)) (hc : ∀ a, a+2 ≤ M.chartCost (Z a)) :
    ¬ V.HasSectorJets I Z := by
  rintro ⟨u,g,e,hu,hg,he,h,E,hr,hj,hv⟩
  obtain ⟨heq,hb⟩ := E.optimal_components ⟨hg,hu⟩ hj hr hM hA (.of_forall hz)
  obtain ⟨N,hN⟩ := hv.height hs hu
  apply V.bandScale_contradiction hi hc (hb.of_power_scale he h) (N := e*N)
  filter_upwards [heq,hN,h] with a heq hN h
  rw [pow_mul]
  exact (congrArg V.intrinsicHeight heq).le.trans (hN.trans (Nat.pow_le_pow_left h N))

end
end ZilberPink.Coordinates.Variation
