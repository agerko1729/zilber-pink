import ZilberPink.RelativeLineDominance
import ZilberPink.RelativeLinePoint
import ZilberPink.RelativeLineHorizontal
import ZilberPink.JointDominanceCover
import ZilberPink.FaithfulPiece

/-!
# Stable Betti inclusions after dominant pullback

A faithful spread is needed on the target. On the source
a dense open with faithful spreads suffices, and such an
open always exists.
-/

namespace ZilberPink.Coordinates

open Set Function ProjectiveModel
noncomputable section

variable {A B : ModelObj} {z : A.X} (D : FaithfulSpread A z) {r : ℕ} (V : Variation A.M r)
  {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)

theorem FaithfulSpread.finite_iff_dominant_betti (hd : DenseRange f) (y : B.X) :
    D.FiniteTraceOrbit V ↔ (V.pullback hf).StableBetti y := by
  refine ⟨fun h => ((D.finite_iff_stableBetti V z).mp h).pullback hf y,fun h => ?_⟩
  obtain ⟨P,hP⟩ := B.exists_faithful_piece
  let u : P.B.X := Classical.arbitrary _
  obtain ⟨K⟩ := hP u
  obtain ⟨L⟩ := D.exists_at (f (P.val u))
  have he : DenseRange P.val := dense_iff_closure_eq.mpr P.closure_range
  have ht : (V.pullback (hf.comp P.regular)).StableBetti u := h.pullback P.regular u
  have hc := (K.finite_iff_stableBetti _ u).mpr ht
  have hi := (FaithfulSpread.finiteTraceOrbit_iff_dominant (hf.comp P.regular) K L V
    (hd.comp he hf.continuous)).mp hc
  exact (L.finite_iff_at D V).mp hi

theorem FaithfulSpread.primitive_iff_dominant_betti (hd : DenseRange f) (y : B.X) :
    D.HasPrimitiveInclusion V ↔ (V.pullback hf).StableBetti y :=
  (D.finite_iff_primitive V).symm.trans (D.finite_iff_dominant_betti V hf hd y)

include hf in
theorem FaithfulSpread.finite_of_stable_dominant (hd : DenseRange f) (hb : B.M.StableOverAlgebraics) :
    D.FiniteTraceOrbit V := by
  let y : B.X := Classical.arbitrary _
  let W := V.pullback hf
  apply (D.finite_iff_dominant_betti V hf hd y).mpr
  refine ⟨B,hb,id,B.M.regular_id,r,W.piMatrices (B.M.point y),1,?_,?_⟩
  · exact fun _ _ h => by simpa only [Matrix.one_mulVec] using h
  intro g
  rw [mul_one,one_mul]
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at h
  subst g
  rfl

namespace AffineLine.ArithmeticChart

variable {P : Finset ℂ} (L : ArithmeticChart P) (G : B.M.CurveProjection P)

include hf L G in
theorem finite_of_dominant (hd : DenseRange f) : D.FiniteTraceOrbit V := by
  let y : B.X := Classical.arbitrary _
  obtain ⟨E,_,he⟩ := L.exists_horizontal G y
  refine (D.finite_iff_dominant_betti V hf hd y).mpr ?_
  exact (E.finite_iff_stableBetti _ y).mp (he _ (V.pullback hf)).1

include G in
theorem realization_of_cover (hc : IsCoveringMap hf.onPoints) (ho : Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite) :
    ∃ R : V.MovingLoopRealization A.smooth, R.C = B ∧ R.B = L.target := by
  let y : B.X := Classical.arbitrary _
  have hi := L.finite_kernel G (V.pullback hf) y
  exact hi.exists_realization_cover hc ho hh L.stable (L.target_lifts _)

end AffineLine.ArithmeticChart

theorem FaithfulSpread.finite_of_arithmeticCurve (R : A.M.SurjectiveCurve) (L : AffineLine.ArithmeticChart R.P) :
    D.FiniteTraceOrbit V := by
  let x := R.C.M.value R.w
  obtain ⟨E⟩ := D.exists_at (R.f x)
  exact (E.finite_iff_at D V).mp (R.finiteTraceOrbit_of_arithmeticChart L V x E)

end
end ZilberPink.Coordinates
