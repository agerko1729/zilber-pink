import ZilberPink.TubeModelConclusion
import ZilberPink.TubePrincipalMatches
import ZilberPink.TubeEnvelope

/-!
# Only puncture sets exceptional on every arithmetic envelope remain in the matching test
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

theorem TubeModel.envelope_nonempty (P : Finset ℂ) :
    ∃ w : ℂ, IsAlgebraic ℚ w ∧ Nonempty (Envelope P w) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨w,hw,hx⟩ := Specialization.algebraic_near (coord u) ((PathCover.isOpen_punctured P).mem_nhds (coord_notMem u))
  exact ⟨w,hx,exists_envelope P hx hw⟩

def TubeModel.AlwaysExceptional (P : Finset ℂ) : Prop :=
  ∀ (w : ℂ), IsAlgebraic ℚ w → ∀ D : Envelope P w, D.b ∈ Family.exceptionalParameters D.T D.j

theorem TubeModel.Envelope.fullMatches {P : Finset ℂ} {w : ℂ} (D : Envelope P w) (hw : IsAlgebraic ℚ w)
    (hy : D.b ∉ Family.exceptionalParameters D.T D.j)
    (V : WeightedVariation (model P) 0) {z : Space P} (hV : V.V.FullMonodromyLie (smooth P) z) :
    V.arithmeticFullMatches (A := ClosedFamily.plane P) = univ := by
  have h : ∀ (U : WeightedVariation (model (D.F.X D.b).P) 0) (b : Space (D.F.X D.b).P),
      U.V.FullMonodromyLie (smooth _) b → U.arithmeticFullMatches (A := ClosedFamily.plane _) = univ :=
    fun U _ hU => D.F.fullMatches_off_exceptional D.presents D.hj D.hp D.stationary (D.arithmeticMark hw) hy U hU
  rw [D.center] at h
  exact h V z hV

/-- The remaining line test, with the same ranks and domain dimensions as
`OneArithmeticMatch`. Exceptional means membership for *every* arithmetic
envelope and algebraic ordinary marking. -/
def ExceptionalArithmeticMatch : Prop :=
  ∀ (p : PrimeChart.Pol 1) (hp : p ≠ 0),
    ¬ PrimeChart.ArithmeticProjection.Algebraic p → AlwaysExceptional (AffinePrincipal.punctureSet p) →
    let A := AffinePrincipal.obj p hp
    ∀ (V : WeightedVariation A.M 0) (z : A.X), V.V.FullMonodromyLie A.smooth z →
      4 ≤ V.r → (∀ x, V.V.monodromyDimension x = V.r) →
      V.V.data.p (whole A.X) = 1 → 1 < V.V.data.a (whole A.X) →
      V.arithmeticFullMatches.Nonempty

theorem oneArithmeticMatch_iff_exceptional : OneArithmeticMatch ↔ ExceptionalArithmeticMatch := by
  constructor
  · exact fun h p hp ha _ => h p hp ha
  intro h p hp ha A V z hv hr hm hd hi
  by_cases he : AlwaysExceptional (AffinePrincipal.punctureSet p)
  · exact h p hp ha he V z hv hr hm hd hi
  apply AffinePrincipal.full_match_of_plane p hp _ V z hv
  intro W x hx
  unfold AlwaysExceptional at he
  push Not at he
  obtain ⟨w,hw,D,hy⟩ := he
  rw [D.fullMatches hw hy W hx]
  exact ⟨x,mem_univ _⟩

theorem analyticZilberPink_iff_rationalPoints_of_exceptionalMatch (h : ExceptionalArithmeticMatch) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rationalPoints_of_oneMatch (oneArithmeticMatch_iff_exceptional.mpr h)
end
end ZilberPink.Coordinates
