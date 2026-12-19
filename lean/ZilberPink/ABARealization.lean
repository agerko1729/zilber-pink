import ZilberPink.ABAArithmetic

/-!
# Separating realization and arithmetic finiteness

The base of the original system need not have arithmetic
coordinates. The system may be represented using a different
stable base. The existence of that representation is kept
separate from the finiteness question on stable bases.
-/

namespace ZilberPink.Coordinates

/-- Existence of a representation on a cover, without an estimate
on the ambient system or its powers. -/
def FullLieRepresentability : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (W : WeightedVariation M 0) (z : X),
    W.V.FullMonodromyLie hs z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole X) → Nonempty W.RepresentedOnCover

theorem projectivePowersClosed_all : ProjectivePowersClosed (fun _ => True) := fun _ _ _ _ _ => trivial

theorem fullLieArithmetic_iff_representability :
    FullLieArithmetic ↔ FullLieRepresentability ∧ FullLieArithmeticOn (fun _ => True) := by
  constructor
  · intro h
    constructor
    · intro X _ _ n M hs W z hw hr hd
      obtain ⟨R,_⟩ := h X n M hs W z hw hr hd
      exact ⟨R⟩
    apply (fullLieArithmeticOn_iff_finiteOptima projectivePowersClosed_all).mpr
    intro B _ _ r V
    exact V.finiteOptima_of_fullLieRealizations B.smooth (B.M.fixedPart B.smooth) (h _ _ _ B.smooth)
  rintro ⟨hr,hf⟩ X _ _ n M hs W z hw hk ha
  obtain ⟨R⟩ := hr X n M hs W z hw hk ha
  exact ⟨R,hf.joint projectivePowersClosed_all R.B trivial R.stable R.W⟩

theorem arithmeticFiniteness_of_representability (hr : FullLieRepresentability)
    (hf : FullLieArithmeticOn (fun _ => True)) (hg : NoncompactGeometry) : ArithmeticFiniteness :=
  arithmeticFiniteness_of_fullMonodromy (fullLieArithmetic_iff_representability.mpr ⟨hr,hf⟩) hg

end ZilberPink.Coordinates
