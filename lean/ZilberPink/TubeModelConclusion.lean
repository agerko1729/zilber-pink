import ZilberPink.TubeModelPersistent
import ZilberPink.LowFamilyConclusion

/-!
# Arithmetic realization for all fiber systems off one meagre subset
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

variable {L : Mat r}

open Configuration Equations.Filtered.Exceptional
variable {k n l : ℕ}

variable {T : ModelObj} (F : Family T.M.Points q) {j : Fin T.n} {s : Fin q → Fin T.n}

open TubeModel
variable {ht : T.M.StableOverAlgebraics} {v : Fin q → RelativeLine.Site ht} (h : Presents v F)
    (hj : ∀ z, T.M.rep z j ≠ 0) (hp : ∀ z, deleted s (T.M.chart j z) = (F.X (T.M.point z)).P)
    (hm : F.stationary) (hx : F.arithmeticMark) {y : T.M.Points}

include h hj hp hm hx

/-- The comparison matrix is complex. Its columns are independent
and it intertwines the return matrices on *all* based loops. -/
theorem inclusion_off_exceptional (hy : y ∉ exceptionalParameters T j)
    {V : Variation (model (F.X y).P) r}
    (J : V.MonodromySplit (smooth _) (ClosedFamily.mark (F.X y).w)) :
    ∃ (L : F.VerticalLift y V J) (W : WeightedVariation (obj v).M 0) (A : Matrix (Fin W.r) (Fin J.s) ℂ),
      W.r = L.H.index * J.s ∧ Injective A.mulVec ∧ ∀ g : (model (F.X y).P).Loops (ClosedFamily.mark (F.X y).w),
        (W.V.pullback (h.fiber_regular y)).piMatrices _ g * A = A * J.moving.variation.piMatrices _ g := by
  have m := VerticalLift.persistent_off_exceptional (E := J) (ht := ht) hj hp hm hx hy
  obtain ⟨L⟩ := m.lift
  exact ⟨L,L.exists_inclusion h (L.hasFlags_of_persistent h hj hp m)⟩

theorem realization_off_exceptional (hy : y ∉ exceptionalParameters T j)
    (V : Variation (model (F.X y).P) r) :
    ∃ R : V.MovingLoopRealization (smooth _), R.C = ClosedFamily.plane (F.X y).P ∧ R.B = obj v := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth (smooth _) (ClosedFamily.mark (F.X y).w)
  have m := VerticalLift.persistent_off_exceptional (E := E) (ht := ht) hj hp hm hx hy
  exact m.realization h hj hp

/-- The base and exceptional set are independent of the rank, weight,
polarization and fixed part. No descent of the original filtration
or connection to a number field is asserted. -/
theorem arithmetic_family :
    ∃ A : Set T.M.Points, IsMeagre A ∧ Dense Aᶜ ∧ ((Order.height (whole T.X)).toNat ≤ 1 → A.Countable) ∧
      ∀ y ∉ A, ∀ (r : ℕ) (V : Variation (model (F.X y).P) r),
        ∃ R : V.MovingLoopRealization (smooth _), R.C = ClosedFamily.plane (F.X y).P ∧ R.B = obj v := by
  obtain ⟨h₁,h₂⟩ := exceptional_meagre ht hj
  exact ⟨exceptionalParameters T j,h₁,h₂,exceptional_countable hj,
    fun _ hy _ V => F.realization_off_exceptional h hj hp hm hx hy V⟩

theorem finiteOptima_off_exceptional (hy : y ∉ exceptionalParameters T j)
    (V : Variation (model (F.X y).P) r) (hr : RationalPointTest) : V.FiniteOptima := by
  obtain ⟨R,_⟩ := F.realization_off_exceptional h hj hp hm hx hy V
  exact R.finiteOptima (hr.whole.joint R.B R.stable R.W)

theorem fullMatches_off_exceptional (hy : y ∉ exceptionalParameters T j)
    (V : WeightedVariation (model (F.X y).P) 0) {z : Space (F.X y).P}
    (hv : V.V.FullMonodromyLie (smooth _) z) :
    V.arithmeticFullMatches (A := ClosedFamily.plane (F.X y).P) = univ := by
  obtain ⟨R,_⟩ := F.realization_off_exceptional h hj hp hm hx hy V.V
  exact V.arithmeticFullMatches_of_loopRealization (A := ClosedFamily.plane _) hv R

end Family
end
end ZilberPink.Energy.Characters
