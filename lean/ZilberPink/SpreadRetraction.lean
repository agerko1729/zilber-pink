import ZilberPink.SpreadRange
import ZilberPink.SpreadSubtrace

/-!
# Retractions for stable models with arbitrary marked points

An arithmetic spread can carry a regular retraction to
the original model whenever that model is stable. All
its variations then extend with the same monodromy image.
-/

namespace ZilberPink.Coordinates

open Set Function

variable {A B T : ModelObj} {r : ℕ} {z : A.X}

theorem Variation.pullback_comp_eq (V : Variation T.M r) {g : B.X → T.X} {f : A.X → B.X} {k : A.X → T.X}
    (hg : B.M.RegularInCharts T.M g) (hf : A.M.RegularInCharts B.M f) (hk : A.M.RegularInCharts T.M k)
    (he : g ∘ f = k) : (V.pullback hg).pullback hf = V.pullback hk := by
  subst k
  rfl

theorem PointedSpread.faithful_of_retraction (D : PointedSpread A z)
    {g : D.S.X → A.X} (hg : D.S.M.RegularInCharts A.M g) (he : g ∘ D.i = id) : Injective D.fiberLoops := by
  have ht : hg.onPoints.comp D.regular_i.onPoints = ContinuousMap.id A.M.Points :=
    ContinuousMap.ext fun x => congrArg A.M.point (congrFun he (A.M.value x))
  have hi : Injective (FundamentalGroup.map (hg.onPoints.comp D.regular_i.onPoints) (A.M.point z)) := by
    rw [ht]
    have hh (a : A.M.Loops z) : FundamentalGroup.map (ContinuousMap.id A.M.Points) (A.M.point z) a = a := by
      obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
      change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
      subst a
      rfl
    exact fun _ _ h => (hh _).symm.trans (h.trans (hh _))
  rw [PathCover.loops_comp] at hi
  exact fun _ _ h => hi (congrArg (hg.loops (D.i z)) h)

theorem ModelObj.exists_retracted_spread (A : ModelObj) (hs : A.M.StableOverAlgebraics) (z : A.X) :
    ∃ (D : FaithfulSpread A z) (g : D.S.X → A.X), D.S.M.RegularInCharts A.M g ∧ g ∘ D.i = id := by
  obtain ⟨L,hL⟩ := Spread.exists_data_over (A := A) (z := z) A.intoAmbient_coordinates hs (comp_id _)
  obtain ⟨g,hg,he⟩ := L.exists_map A.intoAmbient_coordinates (comp_id _) hL
  exact ⟨⟨L.pointed,L.exact_loops,L.pointed.faithful_of_retraction hg he⟩,g,hg,he⟩

namespace FaithfulSpread

variable (D : FaithfulSpread A z) {g : D.S.X → A.X} (hg : D.S.M.RegularInCharts A.M g)
    (he : g ∘ D.i = id) (V : Variation A.M r)

theorem finite_of_pullback (W : Variation D.S.M r) : D.FiniteTraceOrbit (W.pullback D.regular_i) :=
  D.finite_of_inclusion _ W 1 (by intro _ _ h; simpa only [Matrix.one_mulVec] using h)
    (fun _ => (mul_one _).trans (one_mul _).symm)

include he in
theorem pullback_retraction : (V.pullback hg).pullback D.regular_i = V :=
  (V.pullback_comp_eq hg D.regular_i A.M.regular_id he).trans rfl

include he hg in
theorem finite_of_retraction : D.FiniteTraceOrbit V := by
  rw [← D.pullback_retraction hg he V]
  exact D.finite_of_pullback _

include he in
theorem range_retraction :
    range ((V.pullback hg).integerPiMatrices (D.i z)) = range (V.integerPiMatrices z) := by
  apply Subset.antisymm
  · have ht : g (D.i z) = z := congrFun he z
    rw [V.integerPiMatrices_pullback]
    exact (range_comp_subset_range (hg.loops _) (V.integerPiMatrices _)).trans_eq (congrArg (fun t => range (V.integerPiMatrices t)) ht)
  have ht := (V.pullback hg).integerPiMatrices_pullback D.regular_i z
  rw [D.pullback_retraction hg he] at ht
  rw [ht]
  exact range_comp_subset_range (D.regular_i.loops _) ((V.pullback hg).integerPiMatrices _)

end FaithfulSpread
end ZilberPink.Coordinates
