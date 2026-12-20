import ZilberPink.DiskGaugeArithmetic
import ZilberPink.GaugeGenericCriterion
import ZilberPink.GaugeRigidity

/-!
# The finite-jet criterion for one independent conjugate
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

open AffineLine
variable {P : Finset ℂ} {n : ℕ} {V : Variation (model P) n} {z : Space P}
    {D : V.MonodromySplit (smooth P) z} {b : Fin D.s → ℤ} {U : Data D.s} {x : ℂ}

theorem Presents.one_germ_iff (h : Presents D b U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : x ∉ P) (hr : RigidAt b U x) {σ : ArithmeticAut} (hs : IndependentAt P U σ) :
    (∃ W, Presents D b W ∧ Defined P W) ↔ ∃ M, Germ b U (act U σ) x M := by
  rw [h.exists_iff_model,arithmetic_iff_one hp h.1 hs]
  obtain ⟨hu,hl,H,_⟩ := h
  exact rigid_local_iff hu (fun i => (hu i).conjugated hp σ) hl (H.conjugate_logarithmicEnds hl hp σ) hx hr

/-- This list depends on the base, the center, the rank and the
filtration indices. It works at once for every presented moving
system of that format whose germ has trivial stabilizer. -/
theorem one_test (D : V.MonodromySplit (smooth P) z) (b : Fin D.s → ℤ)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : x ∉ P) :
    ∃ T, ∀ U, Presents D b U → BoundedFrame P U → RigidAt b U x →
      ∀ σ, IndependentAt P U σ →
        ((∃ W, Presents D b W ∧ Defined P W) ↔ JetTest b U (act U σ) x T) := by
  obtain ⟨T,hT⟩ := finite_jet_iff b hx (fun _ => 1) (PlaneVariation.operationBound D.s P.card + 1)
  exact ⟨T,fun U h hb hr σ hs => (h.one_germ_iff hp hx hr hs).trans
    (hT U _ hb (Fits.acted hb hp σ)).symm⟩

theorem arithmetic_test_of_flatIdeal (D : V.MonodromySplit (smooth P) z)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hi : D.flatIdeal = ⊥) :
    let b := D.moving.variation.label
    ∃ U T, Presents D b U ∧ BoundedFrame P U ∧ (∃ σ, IndependentAt P U σ) ∧
      ∀ σ, IndependentAt P U σ →
        ((∃ W, Presents D b W ∧ Defined P W) ↔ JetTest b U (act U σ) (coord z) T) := by
  obtain ⟨T,hT⟩ := one_test D D.moving.variation.label hp (coord_notMem z)
  obtain ⟨U,hU,hb⟩ := exists_bounded D
  exact ⟨U,T,hU,hb,hU.1.exists_independent,hT U hU hb (hU.rigidAt hi)⟩

end FilteredLine
end
end ZilberPink.Fuchsian
