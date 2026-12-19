import ZilberPink.PeriodOpenDrop
import ZilberPink.FFPeriodZero

/-!
# Removing a constant summand from the generic orbit bound
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace WeightedVariation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {w : ℤ} (V C : WeightedVariation M w)

theorem openOrbitBound_plus_of_frozen (hs : M.Smooth) (z : X) (hp : C.V.data.p (whole X) = 0)
    (h : ∀ L : List X, L.length ≤ C.V.dimPointLie z → (V.withFrozen L).V.OpenOrbitBound) :
    (V.plus C).V.OpenOrbitBound := by
  obtain ⟨L,c,hl,_,he⟩ := V.exists_frozen_shift (C.freeze z) z (fun _ => rfl)
  have h₁ := (h L hl).shift he
  have h₂ := h₁.representation hs (V.withFrozen_quotient (C.freeze z) L).representation
  exact h₂.representation hs (quotient_plus (Variation.LocalHodgeQuotient.refl V.V)
    (C.freeze_quotient_of_period_zero hs hp z)).representation

end WeightedVariation

namespace Variation.MonodromySplit

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)

theorem bound_of_samples
    (h : ∀ L : List A.X, L.length ≤ D.fixed.variation.dimPointLie z →
      (D.moving.weighted.withFrozen L).V.OpenOrbitBound) : V.OpenOrbitBound := by
  have hu : D.joint.V.OpenOrbitBound :=
    D.moving.weighted.openOrbitBound_plus_of_frozen D.fixed.weighted A.smooth z D.zero h
  exact hu.shift (c := 0) fun Y => (D.orbit Y).symm.trans (add_zero _).symm

end Variation.MonodromySplit
end
end ZilberPink.Coordinates
