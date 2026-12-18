import ZilberPink.RemarkingLevel

/-!
# Reduction at arithmetic level

The universal statement is equivalent to its restriction to
integral arithmetic groups acting isometrically and the
dimensions below. The sufficient inputs are only required
under these restrictions.
-/

namespace ZilberPink.Coordinates

open Set

/-- Restrict the open target without changing its strength. -/
def IntegralArithmeticFiniteness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth)
    (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
    (hΓ : V.monodromyGroup z ≤ Γ), V.ArithmeticLevel hs z Γ →
      (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
      (∀ e ∈ Γ, e.integral) →
      4 ≤ r → 0 < V.data.p (whole X) → 2 ≤ V.data.a (whole X) →
      V.ChosenConclusion hΓ (V.periodSingular hΓ)

theorem arithmeticFiniteness_iff_integral : ArithmeticFiniteness ↔ IntegralArithmeticFiniteness := by
  constructor
  · intro h X _ _ n M hs r V z Γ hΓ hl hQ _ _ _ _
    rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
    exact h X n M hs r V z Γ hΓ hl
  · intro h X _ _ n M hs r V z Γ hΓ hl
    by_cases hc : r ≤ 3 ∨ V.data.p (whole X) = 0 ∨ V.data.a (whole X) ≤ 1
    · exact (V.domainConclusion_of_small hs hΓ hl.domain hc).2.2
    obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl.domain
    let W := P.lattice.variation hs
    have hp : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
    have hd : W.data = V.data := P.lattice.data_eq hs
    rw [P.conclusion_iff hΓ, W.hodgeSingular_eq _ P.isometry P.normalizes hs]
    exact h X n M hs r W z _ _ (P.lattice.arithmeticLevel hs hl) P.isometry P.integral
      (by omega) (by rw [hd]; omega) (by rw [hd]; omega)

/-- Sufficient hypotheses for the cases left by the reduction.
No universal construction of these inputs is known here. -/
def ArithmeticInputs : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth)
    (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
    (hΓ : V.monodromyGroup z ≤ Γ), V.ArithmeticLevel hs z Γ →
      (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
      (∀ e ∈ Γ, e.integral) →
      4 ≤ r → 0 < V.data.p (whole X) → 2 ≤ V.data.a (whole X) → V.PeriodInputs hΓ

theorem arithmeticFiniteness_of_inputs (h : ArithmeticInputs) : ArithmeticFiniteness :=
  arithmeticFiniteness_iff_integral.mpr fun X _ _ n M hs r V z Γ hΓ hl hQ hI hr hp ha =>
    V.periodConclusion_of_inputs hΓ hQ hI hs (h X n M hs r V z Γ hΓ hl hQ hI hr hp ha)

end ZilberPink.Coordinates
