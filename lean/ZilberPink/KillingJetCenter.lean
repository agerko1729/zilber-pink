import ZilberPink.KillingJetFinite
import ZilberPink.GaugeRigidityCriterion

/-! The algebraic testing center may be chosen independently of the
base point used to define the moving Lie algebra. -/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates AffineLine Filter LineJet
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : Data r} {a : Fin r → ℤ} {x y : ℂ}

theorem Germ.identity (hx : x ∉ P) : Germ a A A x 1 := by
  have h : Arrow P a A A (fun _ => 1) := Arrow.identity fun _ _ _ => rfl
  refine ⟨fun _ => 1,fun _ => 1,rfl,?_⟩
  filter_upwards [P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx] with t ht
  exact ⟨h.horizontal t ht,h.horizontal t ht,one_mul _,one_mul _,
    ⟨h.filtered t ht,h.preserves t ht⟩,h.filtered t ht,h.preserves t ht⟩

theorem RigidAt.propagate (h : RigidAt a A x) (ha : RationalInParameter P A)
    (hx : x ∉ P) (hy : y ∉ P) : RigidAt a A y := by
  have he : UniqueAt a A A x := ⟨1,Germ.identity hx,h⟩
  obtain ⟨_,_,hm⟩ := he.propagate ha ha hx hy
  exact fun M hM => (hm M hM).trans (hm 1 (Germ.identity hy)).symm

variable {V : Variation (model P) r} {z : Space P} {D : V.MonodromySplit (smooth P) z}
    {b : Fin D.s → ℤ} {U : Data D.s}

theorem Presents.rigidAt_iff_off (h : Presents D b U) (hx : x ∉ P) :
    RigidAt b U x ↔ D.flatIdeal = ⊥ := by
  rw [← h.rigidAt_iff]
  exact ⟨fun hr => hr.propagate h.1 hx (coord_notMem z),fun hr => hr.propagate h.1 (coord_notMem z) hx⟩

theorem killing_test_of_flatIdeal (D : V.MonodromySplit (smooth P) z) (hi : D.flatIdeal = ⊥)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) :
    let a := D.moving.variation.label
    ∃ l N : ℕ, 0 < l ∧ ∃ U, Presents D a U ∧ BoundedFrame P U ∧ Nonempty (Flow U x) ∧
      ∀ F : Flow U x, ((∃ W, Presents D a W ∧ Defined P W) ↔ F.KillingRatios a l N) := by
  obtain ⟨l,N,hl,h⟩ := arithmetic_iff_finite_killing_ratios D D.moving.variation.label hp hx hq
  obtain ⟨A,ha,hb⟩ := exists_bounded D
  exact ⟨l,N,hl,A,ha,hb,exists_flow ha.1 hx,h A ha hb ((ha.rigidAt_iff_off hx).mpr hi)⟩

end
end ZilberPink.Fuchsian.FilteredLine
