import ZilberPink.PointMotionReference
import ZilberPink.PointSectorEscape

/-!
# An escaping jet test on the actual displaced values

For a comparison scale at most polynomial in chart cost,
one needs only the transported filtration and metric bound
at the actual sample. No arithmeticity of that sample or
height estimate for its own generic group is required.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}

def HasDisplacedJets (V : Variation M r) (I : Ultrafilter ℕ) (Z : ℕ → Subvariety X) (c : ℕ) (b : ℕ → X) : Prop :=
  ∃ (u : ℕ → ℕ) (g : ℝ) (d : ℕ), 0 ≤ g ∧ (∀ a, M.chartCost (Z a) ≤ u a) ∧
    (∀ᶠ a in (I : Filter ℕ), u a ≤ (M.chartCost (Z a))^d) ∧
    ∃ E : V.SectorJetData I u g Z, E.Tested ∧ (∃ x m, E.MarkedMetric x m) ∧
      (∀ᶠ a in (I : Filter ℕ), M.rep (b a) E.j ≠ 0) ∧
      ∀ i, Negligible I (M.chartCost ∘ Z) c (fun a => M.chart E.j (b a) i - M.chart E.j (E.y a) i)

theorem HasDisplacedJets.chartSectorJets {V : Variation M r} {I : Ultrafilter ℕ} {Z : ℕ → Subvariety X}
    {c : ℕ} {b : ℕ → X} (h : V.HasDisplacedJets I Z c b)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) {A : Set X} (hA : V.HasPointHeightWitnesses A)
    (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hv : Tendsto (M.chartCost ∘ Z) (I : Filter ℕ) atTop)
    (hb : ∀ᶠ a in (I : Filter ℕ), M.SeparatedSheet (Z a) (M.chartCost (Z a)) (M.chartCost (Z a)^c) (b a)) :
    V.HasChartSectorJets I Z := by
  obtain ⟨u,g,d,hg,hc,hd,E,ht,⟨x,m,hm⟩,hj,he⟩ := h
  have hu : Tendsto u (I : Filter ℕ) atTop := tendsto_atTop_mono hc hv
  have hr := E.nearby_of_displacement ⟨hg,hu⟩ hs hM hA hz hc hv (hd.mono fun a h => ⟨hc a,h⟩) hb hj he hm
  exact ⟨u,g,d,hg,hc,hd,E,ht,Or.inl hr⟩

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}

def MotionEscapeTest (B : ModelObj) {r : ℕ} (V : Variation B.M r) (A : Set B.X) : Prop :=
  ∀ (Z : ℕ → Subvariety B.X), (∀ a, Z a ∈ optima V.data.e (B.M.arithmeticInside A)) →
    (∀ a, a+2 ≤ B.M.chartCost (Z a)) →
    ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ (c : ℕ) (b : ℕ → B.X),
      (∀ᶠ a in (I : Filter ℕ),
        B.M.SeparatedSheet (Z a) (B.M.chartCost (Z a)) (B.M.chartCost (Z a)^c) (b a) ∧
        B.M.SeparatedTests (Z a) (V.bandScale (Z a)) ((V.bandScale (Z a):ℝ)^c) (b a)) →
      ∀ x ∉ range B.regular_intoAmbient.onPoints,
        Tendsto (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) (I : Filter ℕ) (𝓝 x) →
          V.HasSectorJets I Z ∨ V.HasDisplacedJets I Z c b

theorem MotionEscapeTest.sheetEscape (he : B.MotionEscapeTest V A) (hB : B.M.StableOverAlgebraics)
    (hh : V.HasPointHeightWitnesses A) : B.SheetEscapeTest V A := by
  intro Z hz hc I hi c b hb x hx ht
  have hv : Tendsto (B.M.chartCost ∘ Z) (I : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun a => (Nat.le_add_right a 2).trans (hc a)) (tendsto_id.mono_left hi)
  exact (he Z hz hc I hi c b hb x hx ht).imp_right
    (fun h => h.chartSectorJets B.smooth hB hh hz hv (hb.mono fun _ h => h.1))

theorem finite_descent_of_displaced_jets (hB : B.M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hj : V.HasDropJetPatches A) (hh : V.HasPointHeightWitnesses A) (he : B.MotionEscapeTest V A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  finite_descent_of_sheet_tests hB hA hj hh (he.sheetEscape hB hh)

end ZilberPink.Coordinates.ModelObj
