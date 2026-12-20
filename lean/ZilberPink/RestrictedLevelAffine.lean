import ZilberPink.RestrictedLevelConnected
import ZilberPink.RestrictedLevelFinite
import ZilberPink.RestrictedLevelPoints
import ZilberPink.RestrictedLevelPolynomial
import ZilberPink.EmbeddedPeriodCriterion

/-!
# The point test on finite covers of affine principal opens

Only weight one and generically immersive systems are tested. The
polynomial may depend on the system. It must work on every sheet.
-/

namespace ZilberPink.Coordinates

open Function Set AffinePrincipal
noncomputable section

/-- A finite covering in the complex topology given by a regular map
of smooth models. The level condition is imposed in each marking. -/
def ConnectedAffinePointBound (l : ℕ) : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0) (B : ModelObj)
    (f : B.X → (obj p hp).X) (hf : B.M.RegularInCharts (obj p hp).M f),
    Surjective f → IsCoveringMap hf.onPoints → (∀ t, (f ⁻¹' {t}).Finite) →
    ∀ (r : ℕ) (V : Variation B.M r), V.weight = 1 → V.data.p (whole B.X) = d →
      (∀ z, V.monodromyGroup z ≤ V.connectedPrincipalGroup B.smooth z l) →
        ∃ q : PrimeChart.Pol d, q ≠ 0 ∧ ∀ x, V.pointOrbitRank x + d < V.data.a (whole B.X) →
          MvPolynomial.eval (back p (f x)).val q = 0

variable {l : ℕ} [NeZero l]

theorem ConnectedAffinePointBound.immersive (h : ConnectedAffinePointBound l)
    (B : ModelObj) {r : ℕ} (V : Variation B.M r) (hw : V.weight = 1)
    (hp : V.data.p (whole B.X) = sdim (whole B.X)) : V.OpenPointBound := by
  obtain ⟨P,C,f,hf,_,_,_,hd,he,hg⟩ := V.exists_finite_open_connectedLevel l
  let hu := P.regular.comp hf
  let W := V.pullback hu
  apply (V.openPointBound_iff_pullback_of_dimension hu hd he).mpr
  have hW : W.data.p (whole C.X) = sdim (whole C.X) := by
    rw [V.pullback_period hu B.smooth,hu.imageClosure_whole hd,hp,he]
  obtain ⟨d,⟨G⟩⟩ := C.M.exists_coverProjection
  have hD : DenseRange G.sourcePiece.val := dense_iff_closure_eq.mpr G.sourcePiece.closure_range
  apply (W.openPointBound_iff_pullback_of_dimension G.sourcePiece.regular hD G.source_dimension).mpr
  let U : Variation G.sourceModel.M r := W.pullback G.sourcePiece.regular
  have hU : U.data.p (whole G.sourceModel.X) = d :=
    (G.source_period W).trans (hW.trans (G.source_dimension.symm.trans
      (G.project_dimension.symm.trans (dimension G.p G.ne_zero))))
  apply (pointBound_iff_cover_polynomial G.p G.ne_zero U G.project_regular G.project_surjective G.project_finite).mpr
  apply h d G.p G.ne_zero G.sourceModel G.project G.project_regular G.project_surjective G.project_cover
    G.project_finite r U hw hU
  intro z
  change (W.pullback G.sourcePiece.regular).monodromyGroup z ≤
    (W.pullback G.sourcePiece.regular).connectedPrincipalGroup G.sourcePiece.B.smooth z l
  rw [W.pullback_connectedPrincipalGroup l G.sourcePiece.regular hD z]
  exact (W.pullback_monodromyGroup_le G.sourcePiece.regular z).trans (hg _)

theorem analyticZilberPink_iff_connectedAffinePoints : AnalyticZilberPink ↔ ConnectedAffinePointBound l := by
  constructor
  · intro h d p hp B f hf hs _ hh r V hw _ _
    apply (pointBound_iff_cover_polynomial p hp V hf hs hh).mp
    exact ((analyticZilberPink_iff_connectedWeightOne (l := l)).mp h |>.orbit B V hw).points
  intro h
  apply analyticZilberPink_iff_embeddedPoints.mpr
  intro d p hp B W z Γ F hid
  have hl : W.V.ArithmeticLevel B.smooth z Γ :=
    ⟨W.V.preservesDomain_sup_integralDomainGroup B.smooth z,W.V.integralDomainGroup_commensurable_sup B.smooth z⟩
  exact h.immersive B W.V W.weight (F.period_of_identity hl.domain hid _)

end
end ZilberPink.Coordinates
