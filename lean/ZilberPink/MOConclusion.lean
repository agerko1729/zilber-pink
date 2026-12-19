import ZilberPink.MOFull

/-!
# Reduction to weight zero with full monodromy Lie algebra

The arithmetic and noncompact hypotheses are separate.
The implication uses the original quotient throughout.
-/

namespace ZilberPink.Coordinates

def FullLieArithmetic : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth), M.FullLieRealizations hs

def NoncompactFixedPart : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n), M.Smooth → ¬ M.ClassicallyCompact → M.FixedPart

theorem arithmeticFiniteness_of_fullLie (hm : FullLieArithmetic) (hp : NoncompactFixedPart)
    (hg : NoncompactGeometry) : ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ hI hr hd ha hk
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  have hf : M.FixedPart := by
    by_cases hc : M.ClassicallyCompact
    · exact M.fixedPart_compact hs hc
    · exact hp X n M hs hc
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ (V.finiteOptima_of_fullLieRealizations hs hf (hm X n M hs))
  by_cases hc : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl.domain hc
  · exact hg X n M hs r V hr hd ha hc z Γ hΓ hl hQ hI

end ZilberPink.Coordinates
