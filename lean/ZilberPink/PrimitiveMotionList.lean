import ZilberPink.PrimitiveMotionOmission
import ZilberPink.PrimitiveMotionIrreducible
import ZilberPink.FrickeCartanTests
import ZilberPink.MotionNormalizedUniversal

/-!
# Finite lists of rationally irreducible moving characters in the possible ranks
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix AffineLine PathCover Infinitesimal Equations.Filtered Tannakian Arithmetic ConjugateReturn
namespace PrimitiveMotion
variable {P : Finset ℂ} {r s t : ℕ} {z : Space P} {V : Variation (model P) r} {W : Variation (model P) s}

open ScottMotion EllipticMotion
variable (P) (w : punctured P)

def systems (r : ℕ) : Set (Variation (model P) r) :=
  {V ∈ adjointSystems P w r | (r = 3 ∨ r = 6 ∨ 8 ≤ r) ∧ V.monodromyDimension (ClosedFamily.mark w) = r ∧
    V.RationallyIrreducible (A:=ClosedFamily.plane P) (ClosedFamily.mark w)}

def representatives (r : ℕ) : Finset (Variation (model P) r) := (finite_omission_test (systems P w r)).choose

theorem representatives_subset (r : ℕ) : (representatives P w r : Set _) ⊆ systems P w r :=
  (finite_omission_test _).choose_spec.1

def BoundedTest (n : ℕ) : Prop :=
  ∀ r ≤ n, ∀ V ∈ representatives P w r, OmitsDisks V w

variable {P w}

theorem BoundedTest.systems {n : ℕ} (h : BoundedTest P w n) (hr : r ≤ n) (hv : V ∈ systems P w r) :
    OmitsDisks V w := by
  have he := (finite_omission_test (PrimitiveMotion.systems P w r)).choose_spec.2 w
  exact he.mpr (fun U hu => omitsDisks_iff_readings.mp (h _ hr U hu)) V hv

theorem BoundedTest.through {n : ℕ} (h : BoundedTest P w n) : Through P (ClosedFamily.mark w) n := by
  intro r V hl hr _ _ he hV
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth (smooth P) (ClosedFamily.mark w)
  apply (omits_iff_moving M).mpr
  have ha := V.monodromy_dimensions (smooth P) (ClosedFamily.mark w)
  have hb := M.rank_eq.trans he
  refine omitsDisks_change (h.systems (V:=M.moving.variation) (hb.le.trans hr) ?_) _
  exact ⟨moving_mem M,by omega,M.moving_rank_at (A:=ClosedFamily.plane P) _,M.rationallyIrreducible (A:=ClosedFamily.plane P) hV⟩

theorem boundedTest_iff (n : ℕ) : BoundedTest P w n ↔
    ∀ r (V : Variation (model P) r), V.monodromyDimension (ClosedFamily.mark w) ≤ n → OmitsDisks V w := by
  refine ⟨fun h _ _ hv => h.through.omits hv w,fun h r hr V hv => ?_⟩
  exact h r V ((representatives_subset P w r hv).2.2.1.le.trans hr)

theorem omissionTest_iff_bounded : OmissionTest P ↔ ∀ n, BoundedTest P w n := by
  refine ⟨fun h _ _ _ V _ => h.omits V w,fun h => (omissionTest_iff_all P).mpr ?_⟩
  intro r V
  exact (h (V.monodromyDimension (ClosedFamily.mark w))).through.omits le_rfl _
end PrimitiveMotion
end
end ZilberPink.Fuchsian
