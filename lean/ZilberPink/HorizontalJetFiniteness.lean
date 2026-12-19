import ZilberPink.HorizontalJetPatches
import ZilberPink.HorizontalJetHeight
import ZilberPink.HorizontalJetBoundary

/-!
# Finiteness under jet tests on orbit drops

No small sections or graph lifts are required in the
interior. Both height and boundary comparisons are
restricted to optimal arithmetic members.
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}
    (hB : B.M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hj : V.HasDropJetPatches A)

include hB hA hj

theorem arithmetic_finite_of_drop_jets (hh : V.OptimalHeightBound A) (h : B.OptimalBoundaryComparison V A) :
    (optima V.data.e (B.M.arithmeticInside A)).Finite := by
  classical
  by_contra hn
  have he (i : ℕ) : ∃ Z ∈ optima V.data.e (B.M.arithmeticInside A), i+2 ≤ B.M.chartCost Z := by
    by_contra! ht
    apply hn
    exact (B.M.chartBounded_finite (i+2)).subset
      (fun Z hZ => (B.M.chartCost_le_iff hZ.1.2 _).mp (ht Z hZ).le)
  choose Z hz hc using he
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := V.intrinsicScale ∘ Z
  have hu : Tendsto u (I : Filter ℕ) atTop := V.tendsto_intrinsicScale hi hc
  obtain ⟨c,hs⟩ := hB.exists_base_samples
  obtain ⟨b,hb,hs⟩ := hs I u Z hu (.of_forall fun a =>
    (B.M.chartCost_le_iff (hz a).1.2 _).mp (V.chartCost_le_intrinsicScale _))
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
      (hb.mono fun a ha => (hz a).1.1 ha.1)
    let k := 5*(2+(B.n+r*r))
    obtain ⟨g,d,L,D,hg,hD⟩ := hj _ hy I u hi hu (max k c)
    have hg' : (c : ℝ) < g := (Nat.cast_le.mpr (le_max_right _ _)).trans_lt hg
    have hk' : (k : ℝ) ≤ g := (Nat.cast_le.mpr (le_max_left _ _)).trans hg.le
    obtain ⟨t,Y,_,hsmall,hY,hZ⟩ := D.exists_jet_comparison B.smooth hB hA ⟨Nat.cast_nonneg _,hu⟩ hg' hk' ht'
      (hb.mono fun a ha => ⟨ha.1,(hz a).1.1⟩) (V.eventually_mul_intrinsicHeight hi hc) hD
    have hj' := (L.recovers.eventually_of_tendsto ht').mono fun _ h => (h (mem_univ _)).1
    have heq : Z =ᶠ[(I : Filter ℕ)] Y := by
      filter_upwards [hY,hZ (hs L.j hj')] with a hY hZ
      by_contra hn
      exact hY.2.2.not_gt ((hz a).2 _ hY.2.1 (lt_of_le_of_ne hZ hn))
    have hlow : Subpower I (B.M.chartCost ∘ Z) u := by
      intro t
      filter_upwards [heq,hsmall t] with a heq h
      simpa only [Function.comp_apply,heq] using h
    exact V.not_subpower_intrinsicHeight hlow (hh.subpower hu hz hlow)
  exact hh.not_affine_growth hB hA hz (h Z hz hc I hi c b hb x hx ht)

theorem arithmetic_finite_iff_drop_estimates :
    (optima V.data.e (B.M.arithmeticInside A)).Finite ↔ V.OptimalHeightBound A ∧ B.OptimalBoundaryComparison V A :=
  ⟨fun h => ⟨Variation.optimalHeightBound_of_finite h,optimalBoundaryComparison_of_finite h⟩,
    fun h => arithmetic_finite_of_drop_jets hB hA hj h.1 h.2⟩

theorem finite_descent_of_drop_jets (hh : V.OptimalHeightBound A) (hb : B.OptimalBoundaryComparison V A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  have hf := arithmetic_finite_of_drop_jets hB hA hj hh hb
  rw [hj.optima_eq_arithmetic B.smooth hB hA hf]
  exact ⟨hf,fun _ h => h.1.2⟩

theorem finite_descent_compact_of_drop_jets (hh : V.OptimalHeightBound A) (hk : IsCompact (B.M.value ⁻¹' A)) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  finite_descent_of_drop_jets hB hA hj hh (optimalBoundaryComparison_of_compact hk)

end ZilberPink.Coordinates.ModelObj
