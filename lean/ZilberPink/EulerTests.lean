import ZilberPink.EulerArithmetic
import ZilberPink.TransvectionWitness
import ZilberPink.UpperChartsArithmeticPoints
import ZilberPink.SmoothImmersion

/-!
# The three point tests on moving elliptic adjoints
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open AffineLine

namespace Parameter

abbrev lineBase (P : Finset ℂ) : ModelObj := ⟨Space P,2,model P,smooth P⟩

variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}
    (hA : A.LinearEnds a b) (hB : B.LinearEnds c d) {x y z : Space P}
    (hL : A.variation.HasUnipotentLoop B.variation x) (hR : B.variation.HasUnipotentLoop A.variation y)
    (D : (A.variation.directSum B.variation rfl).MonodromySplit (smooth P) z)

theorem LinearEnds.poles (h : A.LinearEnds a b) : a ∈ P ∧ b ∈ P := by
  constructor
  · by_contra ha
    exact (h.avoids (of a ha)).1 rfl
  by_contra hb
  exact (h.avoids (of b hb)).2 rfl

include hL hR in
theorem moving_numerical_iff (Z : Subvariety (Space P)) :
    Z ∈ D.moving.variation.data.numerical ↔ ∃ u ∈ simultaneous A B, (Z : Set (Space P)) = {u} := by
  let V := A.variation.directSum B.variation rfl
  let W := D.moving.variation
  have he : W.data.a = V.data.a := by
    have hg := A.variation.independent_unipotent_derived B.variation rfl (smooth _) hL hR z
    have hh : EndHodge.subspace (derivedSpan (V.genericGroup z)) ≤ D.E.space := by
      rw [D.monodromy]
      exact (congrArg EndHodge.subspace hg).le
    exact funext (V.orbit_of_contains_derived (smooth _) z D.moving hh)
  have hd : V.data.a (whole (Space P)) = 2 :=
    (A.variation.independent_unipotent_ranks B.variation rfl (smooth _) (sdim_whole _).le hL hR z).2.2
  have hm (u : Space P) : W.pointOrbitRank u + 2 ≤ W.data.a (whole (Space P)) ↔ u ∈ simultaneous A B := by
    rw [← W.domain_point,he,V.domain_point,hd,← A.rank_zero_pair B]
    have hn : 0 ≤ V.pointOrbitRank u := Filtered.rank_nonneg _ _
    change V.pointOrbitRank u + 2 ≤ 2 ↔ V.pointOrbitRank u = 0
    omega
  rw [W.numerical_curve_iff (sdim_whole _).le (analyticCover _ (whole _))]
  exact exists_congr fun u => (and_congr_right fun _ => hm u).trans and_comm

include hA hB hL hR in
theorem moving_pointTests_iff (hP : ∀ t ∈ P, IsAlgebraic ℚ t) :
    D.moving.variation.HasPointJetBounds ∧ D.moving.variation.NumericalHeightBound ∧
      (lineBase P).NumericalBoundaryComparison D.moving.variation ↔
      (simultaneous A B).Finite ∧ ∀ u ∈ simultaneous A B, IsAlgebraic ℚ (coord u) := by
  have hs := stable_of_algebraic hP
  have hp (u : Space P) : ∃ (m : ℕ) (L : (model P).ImmersedPlot (whole (Space P)) u m),
      Nonempty (D.moving.variation.ArithmeticPatch L) := by
    obtain ⟨L⟩ := (smooth P).2.immersedPlot u
    exact ⟨_,L,⟨movingPatch hA hB hL hR D (hP _ hA.poles.1) (hP _ hA.poles.2)
      (hP _ hB.poles.1) (hP _ hB.poles.2) L⟩⟩
  exact (ModelObj.point_jets_iff_finite_defined (B := lineBase P) hs (sdim_whole P).le hp).trans
    (finite_defined_iff hs (moving_numerical_iff hL hR D))

end Parameter

theorem pairMoving_pointTests_iff {z : Space triple} (D : pair.MonodromySplit (smooth triple) z) :
    D.moving.variation.HasPointJetBounds ∧ D.moving.variation.NumericalHeightBound ∧
      base.NumericalBoundaryComparison D.moving.variation ↔
      (Parameter.simultaneous first second).Finite ∧
      ∀ u ∈ Parameter.simultaneous first second, IsAlgebraic ℚ (coord u) :=
  Parameter.moving_pointTests_iff first_ends second_ends first_loop second_loop D algebraic_triple

namespace Dilation

theorem moving_pointTests_iff {c : ℂ} (h : c ≠ 0) (hp : c ≠ 1) (hm : c ≠ -1) (hc : IsAlgebraic ℚ c)
    {z : Space (poles c)} (D : (system h).MonodromySplit (smooth (poles c)) z) :
    D.moving.variation.HasPointJetBounds ∧ D.moving.variation.NumericalHeightBound ∧
      (slopeBase c).NumericalBoundaryComparison D.moving.variation ↔
      (Parameter.simultaneous (left c) (right h)).Finite ∧
      ∀ u ∈ Parameter.simultaneous (left c) (right h), IsAlgebraic ℚ (coord u) :=
  Parameter.moving_pointTests_iff (left_ends c) (right_ends h)
    (independent_loops h hp hm z).1 (independent_loops h hp hm z).2 D (algebraic_poles hc)

end Dilation
end
end ZilberPink.Legendre
