import ZilberPink.EADerived
import ZilberPink.EARestriction
import ZilberPink.EAClasses

/-!
# Reduction to an integral variation on the generic derived Lie algebra

Working in a common reference marking is important. No
hypothesis on monodromy being connected, normal in the
generic group or dense in the derived group is used here.
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X)

theorem capturesBrackets_of_derived {U : Submodule ℂ (Vec (r * r))}
    (h : subspace (derivedSpan (V.genericGroup z)) ≤ U) : (V.based hs z).CapturesBrackets U := by
  intro x T hx
  let W := V.based hs z
  have hB := (W.polarized x x (W.covers x)).basis
  have hl := lieSpace_mono (W.markedGroup_rational (W.covers x))
    (V.rational_genericGroup hs z) (V.based_markedGroup hs z x)
  apply h
  rw [mem_subspace, unpack_pack]
  exact bracket_mem_derivedSpan (hl hx) (hl (grade_mem_lie _ _ _ hB))

theorem orbit_of_contains_derived {E : IntegralEmbedding (r * r) s}
    (D : (V.based hs z).endomorphisms.Subsystem E)
    (h : subspace (derivedSpan (V.genericGroup z)) ≤ E.space) (Z : Subvariety X) :
    D.variation.data.a Z = V.data.a Z := by
  rw [(V.based hs z).orbit_subsystem D (V.capturesBrackets_of_derived hs z h), V.based_data]

/-- The subvariation has the same orbit dimensions, optimality
defect and special subvarieties as the starting variation. -/
theorem exists_derivedVariation :
    ∃ (s : ℕ) (E : IntegralEmbedding (r * r) s) (D : (V.based hs z).endomorphisms.Subsystem E),
      E.space = subspace (derivedSpan (V.genericGroup z)) ∧
        D.variation.data.a = V.data.a ∧ D.variation.data.e = V.data.e ∧
          D.variation.data.special = V.data.special ∧ (D.variation.FiniteOptima ↔ V.FiniteOptima) := by
  obtain ⟨s, E, he, ⟨D⟩⟩ := V.exists_derivedSubsystem hs z
  have ha := V.orbit_of_contains_derived hs z D he.ge
  have hd : D.variation.data.e = V.data.e := funext fun Z => congrArg (· - sdim Z) (ha Z)
  refine ⟨s, E, D, he, funext ha, hd, ?_, ?_⟩
  · exact D.variation.special_eq_of_orbit_shift hs (c := 0) fun Z => (ha Z).trans (add_zero _).symm
  · unfold FiniteOptima
    rw [hd]

end ZilberPink.Coordinates.Variation
