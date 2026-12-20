import ZilberPink.FrozenPowerInputs
import ZilberPink.ShortPowerElliptic

/-! Adding arbitrary period-zero variations to the bounded-period elliptic criterion. -/

namespace ZilberPink.Legendre.Factors

open Coordinates Set ShortPower WeightedVariation
noncomputable section

def PointEllipticFixedThrough (d : ℕ) : Prop :=
  ∀ (A : ModelObj) (V C : WeightedVariation A.M 1),
    (V.plus C).V.data.p (whole A.X) ≤ d → C.V.data.p (whole A.X) = 0 → PointDecomposable V → (V.plus C).V.FiniteOptima

theorem pointEllipticFixedThrough_iff (d : ℕ) : PointEllipticFixedThrough d ↔ Test d standard := by
  constructor
  · intro h
    apply (pointEllipticThrough_iff d).mp
    intro A V hp hv
    have hi := h A V (empty A.M 1)
    rw [plus_empty] at hi
    exact hi hp rfl hv
  intro h A V C hp hc hm
  exact (test_iff_fixed d standard).mp h A V C hp hc hm.matches_standard

theorem pointEllipticFixedThrough_one_iff :
    PointEllipticFixedThrough 1 ↔ DisjointCusp.ArithmeticTriples ∧ DisjointCusp.RemainingPairs := by
  rw [pointEllipticFixedThrough_iff,←pointEllipticThrough_iff,pointEllipticThrough_one_iff]

variable {d : ℕ} {A : ModelObj} {V : WeightedVariation A.M 1} {r : ℕ} {T : Variation A.M r}

theorem PointDecomposable.finite_represented_fixed (hv : PointDecomposable V) (h : Test d standard)
    (C : WeightedVariation A.M 1) (hc : C.V.data.p (whole A.X) = 0)
    (hr : (V.plus C).V.LocalHodgeRepresentation T) (hp : T.data.p (whole A.X) ≤ d) : T.FiniteOptima :=
  h.finite_represented_fixed hv.matches_standard C hc hr hp

theorem PointEllipticFixedThrough.finite_input (h : PointEllipticFixedThrough d) (C : WeightedVariation A.M 1)
    {S : Set A.X} (hs : IsClosed S)
    (hv : ∀ x ∈ S, ∃ (k : ℕ) (s : Fin k → ℂ), Nonempty (Decomposition V.V.label (V.V.H x x) s))
    (hc : ∀ Y ∈ inside S, C.V.data.p Y = 0)
    (hp : ∀ Y ∈ inside S, (V.plus C).V.data.p Y ≤ d) :
    (optima (V.plus C).V.data.e (inside S)).Finite := by
  letI := A.M.noetherian
  apply finite_optima_of_local_drops hs
  intro Y hY
  obtain ⟨P⟩ := A.exists_smoothPiece Y
  let U := pullback P.regular V
  let F := pullback P.regular C
  have hu : PointDecomposable U := fun x => hv _ (hY (P.range_val.subset ⟨x,rfl⟩).2)
  have hf : F.V.data.p (whole P.B.X) = 0 := by
    change (C.V.pullback P.regular).data.p _ = _
    rw [C.V.pullback_period P.regular A.smooth,P.image_of_whole,hc Y hY]
  have he : (U.plus F).V.data.p (whole P.B.X) ≤ d := by
    change ((V.plus C).V.pullback P.regular).data.p _ ≤ _
    rw [(V.plus C).V.pullback_period P.regular A.smooth,P.image_of_whole]
    exact hp Y hY
  exact P.source_drops_of_nondense (V.plus C).V
    ((U.plus F).V.numerical_nondense_of_finiteOptima (h P.B U F he hf hu))

end
end ZilberPink.Legendre.Factors
