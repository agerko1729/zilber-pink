import ZilberPink.ArithmeticComparison
import ZilberPink.BKUFieldSpecials
import ZilberPink.BKUFieldRank

/-!
# One projector witnessing failure of descent for an optimum

The point and its rational projector are independent of the arithmetic
patch and of the parametrization of the arithmetic envelope. The
polynomial relation and the direction of differentiation can vary.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    (hB : B.M.StableOverAlgebraics) {A : Set B.X} {Z : Subvariety B.X}

theorem optimum_envelope_gap (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hz : Z ∈ optima V.data.e (inside A))
    (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) :
    2 ≤ sdim (hB.envelope Z) - sdim Z + 1 ∧
      sdim (hB.envelope Z) - sdim Z + 1 ≤ V.data.a (hB.envelope Z) - V.data.a Z := by
  have hlt : Z < hB.envelope Z := lt_of_le_of_ne (hB.le_envelope Z)
    (fun he => hn ((hB.envelope_eq_iff Z).mp he.symm))
  have hd := sdim_strictMono B.smooth.1 hlt
  have he := hz.2 (hB.envelope Z) (B.M.arithmeticClosure_minimal hA hz.1) hlt
  change V.data.a Z - sdim Z < V.data.a (hB.envelope Z) - sdim (hB.envelope Z) at he
  omega

/-- No finiteness of either set of optima is required. The assertion
about patches concerns every patch available at the chosen point. -/
theorem exists_optimum_projector_failure (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hz : Z ∈ optima V.data.e (inside A))
    (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) :
    ∃ x ∈ (Z : Set B.X), hB.envelope (ZilberPink.point x) = hB.envelope Z ∧
      V.pointOrbitRank x = V.data.a Z ∧
      V.pointOrbitRank x + 2 ≤ V.data.a (hB.envelope (ZilberPink.point x)) ∧
      ∀ s (L : B.M.ImmersedPlot (whole B.X) x s) (D : V.ArithmeticPatch L)
        (P : ProjectiveModel.FieldProjection hB L),
        ¬ D.projectorPatch.ShortSlots P (V.gradingVector x) ∧
        D.projectorPatch.LinearFailure P (V.gradingVector x) := by
  obtain ⟨x,hx,he,hm⟩ := V.exists_point_envelope_max hB Z
  obtain ⟨h₁,h₂⟩ := V.optimum_envelope_gap hB hA hz hn
  have hg : V.pointOrbitRank x + 2 ≤ V.data.a (hB.envelope (ZilberPink.point x)) := by
    rw [he,hm]
    omega
  have ht : V.pointOrbitRank x < V.data.a (hB.envelope (ZilberPink.point x)) := by omega
  exact ⟨x,hx,he,hm,hg,fun _ _ D P =>
    ⟨fun h => ht.ne ((D.short_projector_iff P).mp h),D.projector_linearFailure P ht⟩⟩

end
end ZilberPink.Coordinates.Variation
