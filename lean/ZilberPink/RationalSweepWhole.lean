import ZilberPink.RationalSweepProjection

/-!
# The arithmetic point test on the whole rational base

The extension to all stable bases allows competitors and
candidates defined over the algebraic numbers in any complex
closed input.
-/

namespace ZilberPink.Coordinates.RationalSweep

open Set CMSweep
noncomputable section

/-- Only strict arithmetic point drops relative to the whole base. -/
def ArithmeticTest : Prop :=
  ∀ E : EmbeddedSystem, E.RationalBase → E.V.BoundsArithmeticPoints (whole E.B.X)

theorem arithmeticTest_iff : ArithmeticTest ↔ ArithmeticPointBound := by
  constructor
  · intro h
    have h' : EmbeddedThrough 0 := fun E he => (zero_iff _ _).mpr (h E he)
    exact fun _ q hq W Y hy => (zero_iff _ _).mp (h'.bound (stable_open q hq) W.V Y hy)
  exact fun h E he => (zero_iff _ _).mp (embedded_of_through h.zero E he)

variable {A : ModelObj} {r : ℕ}

theorem ArithmeticTest.drops (h : ArithmeticTest) (ha : A.M.StableOverAlgebraics)
    (V : Variation A.M r) (Y : Subvariety A.X) (hY : Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X)) :
    V.BoundsArithmeticDrops Y :=
  (bound_iff V Y).mp fun k => (embedded_of_through ((arithmeticTest_iff.mp h).through k)).bound ha V Y hY

theorem ArithmeticTest.competitors (h : ArithmeticTest) (ha : A.M.StableOverAlgebraics)
    (V : Variation A.M r) : ArithmeticCompetitors V :=
  (arithmeticCompetitors_iff ha V).mpr (h.drops ha V)

theorem arithmeticTest_iff_competitors :
    ArithmeticTest ↔ ∀ A : ModelObj, A.M.StableOverAlgebraics → ∀ (r : ℕ) (V : Variation A.M r), ArithmeticCompetitors V := by
  refine ⟨fun h _ ha _ V => h.competitors ha V,fun h E he => ?_⟩
  have hd := (arithmeticCompetitors_iff he.stable E.V).mp (h E.B he.stable _ E.V)
  exact (zero_iff _ _).mp ((bound_iff _ _).mpr (hd _ E.B.M.definedOverAlgebraics_univ) 0)

theorem ArithmeticTest.finite_arithmetic_optima (h : ArithmeticTest) (ha : A.M.StableOverAlgebraics)
    (V : Variation A.M r) {D : Set A.X} (hD : IsClosed D) :
    {Z ∈ optima V.data.e (inside D) | Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X)}.Finite := by
  apply (h.competitors ha V D hD).subset
  rintro Z ⟨hz,hZ⟩
  exact ⟨⟨hz.1,hZ⟩,fun Y hy => hz.2 Y hy.1⟩

theorem ArithmeticTest.finite_of_few_specials (h : ArithmeticTest) (ha : A.M.StableOverAlgebraics)
    (V : Variation A.M r) (hf : (exceptionalSpecials V).Finite) : V.FiniteOptima :=
  finite_of_transfer ha V (generic_transfer _ _ (loss_of_few_specials _ _ hf)) (h.drops ha V)

theorem rationalPointTest_iff_loss : RationalPointTest ↔ ArithmeticTest ∧ MovingComparison GenericLoss := by
  rw [arithmeticTest_iff,CMSweep.rationalPointTest_iff_loss]

end
end ZilberPink.Coordinates.RationalSweep
