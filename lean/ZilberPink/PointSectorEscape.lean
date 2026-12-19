import ZilberPink.PointSectorScale
import ZilberPink.PointSheetFiniteness

/-!
# An alternative test for escaping arithmetic optima

The test is imposed only for centers satisfying both
separations and the arithmetic approximation estimate.
At chart-cost scales it needs no generic volume bound.
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}

def SheetEscapeTest (B : ModelObj) {r : ℕ} (V : Variation B.M r) (A : Set B.X) : Prop :=
  ∀ (Z : ℕ → Subvariety B.X), (∀ a, Z a ∈ optima V.data.e (B.M.arithmeticInside A)) →
    (∀ a, a+2 ≤ B.M.chartCost (Z a)) →
    ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ (c : ℕ) (b : ℕ → B.X),
      (∀ᶠ a in (I : Filter ℕ),
        B.M.SeparatedSheet (Z a) (B.M.chartCost (Z a)) (B.M.chartCost (Z a)^c) (b a) ∧
        B.M.SeparatedTests (Z a) (V.bandScale (Z a)) ((V.bandScale (Z a):ℝ)^c) (b a)) →
      ∀ x ∉ range B.regular_intoAmbient.onPoints,
        Tendsto (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) (I : Filter ℕ) (𝓝 x) →
          V.HasSectorJets I Z ∨ V.HasChartSectorJets I Z

theorem EscapeTest.sheetEscape (h : B.EscapeTest V A V.HasSectorJets) : B.SheetEscapeTest V A :=
  fun Z hz hc I hi c b hb x hx ht => Or.inl (h Z hz hc I hi c b (hb.mono fun _ h => h.2) x hx ht)

theorem SheetEscapeTest.escape (he : B.SheetEscapeTest V A) (hB : B.M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics B.M.chow A) (hj : V.HasDropJetPatches A) (hh : V.HasPointHeightWitnesses A) :
    B.EscapeTest V A V.HasSectorJets := by
  classical
  intro Z hz hc I hi _ _ _ _ _ _
  let u := B.M.chartCost ∘ Z
  have hu : Tendsto u (I : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun a => (Nat.le_add_right a 2).trans (hc a)) (tendsto_id.mono_left hi)
  let v := V.bandScale ∘ Z
  obtain ⟨c,hs⟩ := hB.exists_separatedSheet_two
  let P := fun a b => B.M.SeparatedSheet (Z a) (u a) (u a ^ c) b ∧
    B.M.SeparatedTests (Z a) (v a) ((v a:ℝ)^c) b
  have hp : ∀ᶠ a in (I : Filter ℕ), ∃ b, P a b := by
    filter_upwards [hu.eventually hs] with a h
    obtain ⟨b,hb,hb'⟩ := h _ ((B.M.chartCost_le_iff (hz a).1.2 _).mp le_rfl) (v a)
      (V.chartCost_le_bandScale _)
    exact ⟨b,hb,by rw [← Nat.cast_pow]; exact hb'⟩
  let b := fun a => if h : ∃ b, P a b then h.choose else Classical.arbitrary B.X
  have hb : ∀ᶠ a in (I : Filter ℕ), P a (b a) := hp.mono fun a h => by
    simpa only [b,dif_pos h] using h.choose_spec
  let f := B.regular_intoAmbient.onPoints
  haveI := B.ambient.M.compactSpace_points_iff.mpr B.ambient_projective.classicallyCompact
  obtain ⟨x,_,ht⟩ := isCompact_univ.ultrafilter_le_nhds (I.map (f ∘ B.M.point ∘ b)) (by simp)
  by_cases hx : x ∈ range f
  · obtain ⟨y,rfl⟩ := hx
    have ht' : Tendsto (B.M.point ∘ b) (I : Filter ℕ) (𝓝 y) :=
      B.intoAmbient_coordinates.isEmbedding_points.isInducing.tendsto_nhds_iff.mpr ht
    have ha : IsClosed A := B.M.isClosed_of_described
      (Chow.described_of_definedOverAlgebraics (B.M.coordinates_pos (b 0)) hA)
    have hy : B.M.value y ∈ A := (ha.preimage B.M.continuous_value).mem_of_tendsto ht'
      (hb.mono fun a ha => (hz a).1.1 ha.2.1)
    let k := 5*(2+(B.n+r*r))
    obtain ⟨g,d,L,D,hg,hD⟩ := hj _ hy I u hi hu (max k c)
    have hg' : (c : ℝ) < g := (Nat.cast_le.mpr (le_max_right _ _)).trans_lt hg
    have hk' : (k : ℝ) ≤ g := (Nat.cast_le.mpr (le_max_left _ _)).trans hg.le
    exact (D.exclude_sheet_samples B.smooth hB hA hh hz hu rfl hg' hk' ht' (hb.mono fun _ h => h.1) hD).elim
  exact (he Z hz hc I hi c b hb x hx ht).resolve_right (Variation.no_chartSectorJets_of_optimal B.smooth hB hA hh hi hz hc)

theorem finite_descent_of_sheet_tests (hB : B.M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hj : V.HasDropJetPatches A) (hh : V.HasPointHeightWitnesses A) (he : B.SheetEscapeTest V A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  finite_descent_of_point_witnesses hB hA hj hh (he.escape hB hA hj hh)

end ZilberPink.Coordinates.ModelObj
