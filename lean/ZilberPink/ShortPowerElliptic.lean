import ZilberPink.ShortPowerCriterion
import ZilberPink.DisjointCuspResidual
import ZilberPink.EllipticModularSystems

/-!
# The bounded-period elliptic test

No analytic choice of factors is assumed. Pointwise
decompositions may change their number of factors,
positions and rational maps from point to point.
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates ModelObj ShortPower WeightedVariation
noncomputable section
variable {A : ModelObj} {V : WeightedVariation A.M 1} {d : ℕ}

def PointEllipticThrough (d : ℕ) : Prop :=
  ∀ (B : ModelObj) (W : WeightedVariation B.M 1), W.V.data.p (whole B.X) ≤ d → PointDecomposable W → W.V.FiniteOptima

theorem PointDecomposable.matches_standard (h : PointDecomposable V) : ShortPower.Matches V standard :=
  fun x => ⟨_,h.match_rank x⟩

theorem pointEllipticThrough_iff (d : ℕ) : PointEllipticThrough d ↔ ShortPower.Test d standard := by
  constructor
  · intro h
    apply inputs_iff.mpr
    intro B f hf hd
    let W := pullback hf (origin.joint line standard (2 * (d+1)))
    exact h B W ((W.V.period_le_sdim _).trans hd) (fun x =>
      (standardParameters.power origin line (2 * (d+1))).pointDecomposable (f x))
  exact fun h _ _ hp hm => h.finite hp hm.matches_standard

theorem pointEllipticThrough_one_iff :
    PointEllipticThrough 1 ↔ DisjointCusp.ArithmeticTriples ∧ DisjointCusp.RemainingPairs := by
  rw [pointEllipticThrough_iff,← DisjointCusp.curveFiniteness_iff]
  exact ⟨fun h k => h.powers origin k,fun h => h 4⟩

theorem PointEllipticThrough.finite_input (h : PointEllipticThrough d) {T : Set A.X} (hc : IsClosed T)
    (hh : ∀ x ∈ T, ∃ (k : ℕ) (s : Fin k → ℂ), Nonempty (Decomposition V.V.label (V.V.H x x) s))
    (hp : ∀ Y ∈ inside T, V.V.data.p Y ≤ d) : (optima V.V.data.e (inside T)).Finite := by
  letI := A.M.noetherian
  apply finite_optima_of_local_drops hc
  intro Y hY
  obtain ⟨S⟩ := A.exists_smoothPiece Y
  let W := pullback S.regular V
  have he : W.V.data.p (whole S.B.X) ≤ d := by
    change (V.V.pullback S.regular).data.p _ ≤ _
    rw [V.V.pullback_period S.regular A.smooth,S.image_of_whole]
    exact hp Y hY
  have hm : PointDecomposable W := fun x => hh _ (hY (S.range_val.subset ⟨x,rfl⟩).2)
  exact S.source_drops_of_nondense V.V (W.V.numerical_nondense_of_finiteOptima (h S.B W he hm))

variable {k : ℕ} {U : Fin k → Variation A.M 2} (hU : ∀ i, (U i).IsElliptic)

theorem pointDecomposable_ellipticSum : PointDecomposable (ellipticSum hU) := by
  choose T hT using fun i => (hU i).exists_decomposition A.smooth
  intro x
  let P := tuple x (fun i => (hU i).weighted) (fun i (_ : Unit) => (T i).value x x)
    (fun i => Classical.choice (hT i x))
  exact ⟨k,fun i => (T i).value x x,⟨P.reindex (fun i => (i,())) (fun ⟨i,_⟩ => ⟨i,rfl⟩) (fun _ => rfl)⟩⟩

theorem ellipticSum_of_short_power (h : ShortPower.Test d standard) (hp : (ellipticSum hU).V.data.p (whole A.X) ≤ d) :
    (ellipticSum hU).V.FiniteOptima :=
  (pointEllipticThrough_iff d).mpr h A _ hp (pointDecomposable_ellipticSum hU)

end
end ZilberPink.Legendre.Factors
