import ZilberPink.LegendreAlgebraicity
import ZilberPink.EulerTests
import ZilberPink.UpperChartsArithmeticPair

/-!
# Arithmetic point estimates on the elliptic pair reduce to finiteness alone
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine
namespace Parameter

variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}

theorem LinearEnds.exceptional_algebraic_coord (h : A.LinearEnds a b) (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    {u : Space P} (hu : A.f u ∈ exceptional) : IsAlgebraic ℚ (coord u) := by
  have ht : coord u = A.f u * (b-a) + a := by
    rw [h.2,linearCoord,div_mul_cancel₀ _ (sub_ne_zero.mpr h.1.symm),sub_add_cancel]
  have ha := hP a h.poles.1
  have hb := hP b h.poles.2
  rw [ht]
  exact ((exceptional_algebraic hu).mul (hb.sub ha)).add ha

variable {x y z : Space P}

theorem moving_tests_iff_finite (hA : A.LinearEnds a b) (hB : B.LinearEnds c d)
    (hL : A.variation.HasUnipotentLoop B.variation x) (hR : B.variation.HasUnipotentLoop A.variation y)
    (D : (A.variation.directSum B.variation rfl).MonodromySplit (smooth P) z)
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) :
    D.moving.variation.HasPointJetBounds ∧ D.moving.variation.NumericalHeightBound ∧
      (lineBase P).NumericalBoundaryComparison D.moving.variation ↔ (simultaneous A B).Finite := by
  rw [moving_pointTests_iff hA hB hL hR D hP]
  exact ⟨And.left,fun h => ⟨h,fun _ hx => hA.exceptional_algebraic_coord hP hx.1⟩⟩

end Parameter

theorem pair_tests_iff_finite :
    pair.HasPointJetBounds ∧ pair.NumericalHeightBound ∧ base.NumericalBoundaryComparison pair ↔
      simultaneousQuadratic.Finite := by
  rw [pair_jetTests_iff]
  refine ⟨And.left,fun h => ⟨h,fun x hx => ?_⟩⟩
  have h : first.f x ∈ exceptional := ⟨first.nonzero _,first.ne_one _,hx.1⟩
  exact (sub_zero (coord x)) ▸ (show IsAlgebraic ℚ (coord x - 0) from exceptional_algebraic h)
end
end ZilberPink.Legendre
