import ZilberPink.BKUFieldLine
import ZilberPink.BKUFieldPositiveMatch
import ZilberPink.BKUFieldPositiveNormalizer
import ZilberPink.BKUFieldPositiveReturn

/-!
# Exact conjugacy of the point projector at maximal rank

On an algebraically punctured line, with full infinitesimal
monodromy, the point Lie algebra at maximal orbit rank is the
monodromy Lie algebra. Ratios of conjugate comparisons from an
arithmetic logarithmic realization normalize it. This gives exact
matching for the transported projector in the descended frame.
-/

namespace ZilberPink

open Coordinates AffineLine Filter
open scoped Topology
noncomputable section

namespace Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {hs : M.Smooth} {V : Variation M r} {z x : X}

theorem FullMonodromyLie.pointLieSpace_of_max (hv : V.FullMonodromyLie hs z)
    (hx : V.pointOrbitRank x = V.data.a (whole X)) :
    V.pointLieSpace x = lieSpace (V.rational_algebraicMonodromy x) := by
  have h := V.genericGroup_eq_of_max hs (V.group_of_max_orbit_smooth hs (Set.mem_univ x) hx)
  have hl := hv.at_point x
  unfold FullMonodromyLie at hl
  rw [hl]
  ext T
  change T ∈ lie (V.markedGroup x x) ↔ T ∈ lie (V.genericGroup x)
  rw [h]

end Coordinates.Variation

namespace Fuchsian

open EndHodge

variable {F : Finset ℂ} {r d : ℕ} {x z : Space F} {V : Variation (model F) r} {A : ℂ → Mat r}
    {L : (model F).ImmersedPlot (whole (Space F)) x d}

namespace Realization

variable (C : Realization V A) (ha : ArithmeticRegular F A)
    (hp : ∀ t ∈ F, IsAlgebraic ℚ t) (he : ∀ y p, C.filtration y p = step V.label 1 p)

private theorem standard_transport (P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L)
    (t : Vec P.d) :
    ((C.standardPatch ha hp he L).projectorPatch (B:=ClosedFamily.plane F)).transported P (V.gradingVector x) t =
      (action (action (C.C x (coord (L.g (P.f t)))))).mulVec (V.gradingVector x) := by
  change (action (action (C.C x (coord (L.g (P.f t))) * (V.transition (V.covers x) (V.covers x)).v))).mulVec _ = _
  rw [V.transition_self, show (1 : RationalChange r).v = 1 from rfl, mul_one]

theorem standardPatch_matching (hl : LogarithmicEnds F A)
    (hx : V.pointLieSpace x = lieSpace (V.rational_algebraicMonodromy x))
    (P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L) :
    ((C.standardPatch ha hp he L).projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (V.gradingVector x) := by
  have hn := C.near_conjugate_normalizer hp hl ha x
  rw [← L.center] at hn
  have hr := (regular_coord L).conjugate_near
  filter_upwards [P.tendsto.eventually (L.plot.eventually_of_near hn), P.tendsto.eventually hr, P.chart]
    with t ht hr hc σ hσ
  rw [L.center] at ht
  have hh : (model F).chart L.j (L.g (P.f t)) = σ ∘ (model F).chart L.j (L.g 0) := by
    rw [L.center, ← P.C.center]
    exact hc.trans hσ
  have hz : σ (coord x) = coord (L.g (P.f t)) := by
    simpa only [Function.comp_apply, L.center] using (hr σ hh).symm
  have h := (V.rational_algebraicMonodromy x).groupNormalizer_le (ht σ hz)
  rw [← hx] at h
  rw [standard_transport, standard_transport, P.origin, L.center]
  exact V.gradingVector_conjugate x σ (C.det x) h

end Realization

/-- One choice of arithmetic comparison works simultaneously for
all projections of the arithmetic envelope in the given plot. -/
theorem ArithmeticConnection.exists_patch_matching_of_max (h : ArithmeticConnection V)
    (hp : ∀ t ∈ F, IsAlgebraic ℚ t) (hv : V.FullMonodromyLie (smooth F) z)
    (hx : V.pointOrbitRank x = V.data.a (whole (Space F)))
    (L : (model F).ImmersedPlot (whole (Space F)) x d) :
    ∃ D : V.ArithmeticPatch L, D.i = x ∧
      ∀ P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L,
        (D.projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (V.gradingVector x) := by
  obtain ⟨A, C, ha, hl, he⟩ := h.filtered hp (HiggsGerm.endVanishing_of_full hv)
  exact ⟨C.standardPatch ha hp he L, rfl,
    C.standardPatch_matching ha hp he hl (hv.pointLieSpace_of_max hx)⟩

end Fuchsian
end
end ZilberPink
