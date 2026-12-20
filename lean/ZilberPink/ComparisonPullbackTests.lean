import ZilberPink.ComparisonPullbackPoints
import ZilberPink.ComparisonAdjointTests
import ZilberPink.ArithmeticSpreadDimension

/-!
# Measuring arithmetic points on another base

A regular map between stable models preserves polynomial
point budgets whenever both points are arithmetic. A map
equivariant for the arithmetic actions preserves this last
condition at every arithmetic source point.
-/

namespace ZilberPink.Coordinates

open Set EndHodge
noncomputable section

variable {S B : ModelObj} {f : S.X → B.X} (hS : S.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics)

theorem ModelObj.defined_point_of_equivariant (he : ∀ σ x, f (hS.act σ x) = hB.act σ (f x)) {x : S.X}
    (hx : Chow.DefinedOverAlgebraics S.M.chow {x}) : Chow.DefinedOverAlgebraics B.M.chow {f x} := by
  letI := S.M.t1
  letI := B.M.t1
  apply hB.defined_of_mapsTo isClosed_singleton
  rintro σ _ rfl
  have ht := (hS.definedOverAlgebraics_iff_invariant isClosed_singleton).mp hx σ
  have hv : hS.act σ x = x := ht.subset (mem_image_of_mem _ (mem_singleton x))
  rw [← he,hv]
  exact mem_singleton _

namespace Variation

variable {r s : ℕ} {V : Variation B.M r} {W : Variation S.M s} {A : Set S.X} {z : S.X}
    (hf : S.M.RegularInCharts B.M f)

theorem MarkedPointBits.pullback_equivariant (hv : V.MarkedPointBits (f '' A))
    (he : ∀ σ x, f (hS.act σ x) = hB.act σ (f x)) : (V.pullback hf).MarkedPointBits A :=
  hv.pullback hf hS hB fun _ hx hc => ⟨mem_image_of_mem _ hx,ModelObj.defined_point_of_equivariant hS hB he hc⟩

include hS hB in
theorem finite_descent_of_regular_measurements (hA : Chow.DefinedOverAlgebraics S.M.chow A)
    (hW : W.FullMonodromyLie S.smooth z) (D : W.MonodromySplit S.smooth z)
    (hh : (∃ F, (V.pullback hf).LoopMap W z F) ∨ ¬ IsMeagre (S.M.value ⁻¹' {x | (V.pullback hf).RepresentsAt W x}))
    (he : ∀ x ∈ A, W.pointOrbitRank x + 2 ≤ W.data.a (whole S.X) →
      Chow.DefinedOverAlgebraics S.M.chow {x} → Chow.DefinedOverAlgebraics B.M.chow {f x})
    (hv : V.MarkedPointBits (f '' (A ∩ {x | W.pointOrbitRank x + 2 ≤ W.data.a (whole S.X)})))
    (hj : D.moving.variation.HasDropJetPatches A) (ha : S.MotionEscapeTest D.moving.variation A) :
    (optima W.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima W.data.e (inside A), Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X) := by
  let K := A ∩ {x | W.pointOrbitRank x + 2 ≤ W.data.a (whole S.X)}
  have hb : (V.pullback hf).MarkedPointBits K :=
    hv.pullback hf hS hB fun _ hx hc => ⟨mem_image_of_mem _ hx,he _ hx.1 hx.2 hc⟩
  rcases hh with ⟨F,hF⟩ | hr
  · exact S.finite_descent_of_loopMap hS hA hW (fun _ _ => rfl) D hF hb hj ha
  have hg : D.E.space = lieSubspace (W.rational_genericGroup S.smooth z) :=
    D.monodromy.trans (congrArg subspace hW)
  exact finite_descent_of_nonmeagre hS hA D.moving hg hr hb hj ha

end Variation
end
end ZilberPink.Coordinates
