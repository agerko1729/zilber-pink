import ZilberPink.PointSheetComparison
import ZilberPink.PointSheetDouble
import ZilberPink.SectorJetBoundary

/-!
# Finiteness with height witnesses at arithmetic points

One set of centers meets two independent requirements.
The chart cost controls arithmetic approximation in
the interior. The intermediate scale gives separation
for the sector test if the centers escape.
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}
    (hB : B.M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hj : V.HasDropJetPatches A)

include hB hA hj

theorem arithmetic_finite_of_point_witnesses (hh : V.HasPointHeightWitnesses A)
    (he : B.EscapeTest V A V.HasSectorJets) :
    (optima V.data.e (B.M.arithmeticInside A)).Finite := by
  classical
  by_contra hn
  have hz' (i : ℕ) : ∃ Z ∈ optima V.data.e (B.M.arithmeticInside A), i+2 ≤ B.M.chartCost Z := by
    by_contra! ht
    apply hn
    exact (B.M.chartBounded_finite (i+2)).subset
      (fun Z hZ => (B.M.chartCost_le_iff hZ.1.2 _).mp (ht Z hZ).le)
  choose Z hz hc using hz'
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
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
    exact D.exclude_sheet_samples B.smooth hB hA hh hz hu rfl hg' hk' ht' (hb.mono fun _ h => h.1) hD
  exact Variation.no_sectorJets_of_optimal B.smooth hB hA hi hz hc
    (he Z hz hc I hi c b (hb.mono fun _ h => h.2) x hx ht)

theorem finite_descent_of_point_witnesses (hh : V.HasPointHeightWitnesses A)
    (he : B.EscapeTest V A V.HasSectorJets) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  have hf := arithmetic_finite_of_point_witnesses hB hA hj hh he
  rw [hj.optima_eq_arithmetic B.smooth hB hA hf]
  exact ⟨hf,fun _ h => h.1.2⟩

theorem finite_descent_compact_of_point_heights (hh : V.ArithmeticPointHeightBound A)
    (hk : IsCompact (B.M.value ⁻¹' A)) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  finite_descent_of_point_witnesses hB hA hj (hh.pointHeightWitnesses hB) (escapeTest_of_compact hk _)

end ZilberPink.Coordinates.ModelObj
