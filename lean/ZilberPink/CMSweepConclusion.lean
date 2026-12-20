import ZilberPink.CMSweepMoving
import ZilberPink.CMSweepCompetitors
import ZilberPink.CMSweepSpecials

/-!
# Arithmetic competitors and the exceptional height test

No bound uniform in the input, variation or rank is required.
The height test concerns only isolated nonarithmetic point
drops whose loss of orbit rank decreases upon passing to
the two arithmetic envelopes.
-/

namespace ZilberPink.Coordinates.CMSweep

open Set AffinePrincipal AffinePrincipal.Incidence
noncomputable section
variable {d r : ℕ} {q : RatPol d} {hq : q ≠ 0}

theorem arithmeticPointBound_iff_competitors : ArithmeticPointBound ↔
    ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0) (r : ℕ) (V : Variation (openObj q hq).M r), ArithmeticCompetitors V :=
  ⟨fun h _ q hq _ V => (arithmeticCompetitors_iff (stable_open q hq) V).mpr (h.all_weights V),
    fun h => arithmeticPointBound_iff.mpr fun d q hq V =>
      (arithmeticCompetitors_iff (stable_open q hq) V.V).mp (h d q hq _ V.V)⟩

theorem ArithmeticPointBound.finite_arithmetic_optima (h : ArithmeticPointBound)
    (V : Variation (openObj q hq).M r) {A : Set (openObj q hq).X} (ha : IsClosed A) :
    {Z ∈ optima V.data.e (inside A) | Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Z : Set _)}.Finite := by
  apply (arithmeticPointBound_iff_competitors.mp h d q hq r V A ha).subset
  rintro Z ⟨hz,hZ⟩
  exact ⟨⟨hz.1,hZ⟩,fun Y hy => hz.2 Y hy.1⟩

theorem ArithmeticPointBound.finite_of_few_specials (h : ArithmeticPointBound)
    (V : Variation (openObj q hq).M r) (hf : (exceptionalSpecials V).Finite) : V.FiniteOptima :=
  finite_of_transfer (stable_open q hq) V (generic_transfer _ _ (loss_of_few_specials _ _ hf)) (h.all_weights V)

theorem rationalPointTest_iff_height : RationalPointTest ↔ ArithmeticPointBound ∧ MovingComparison LossHeight := by
  constructor
  · intro h
    refine ⟨arithmetic_of_points h,fun _ q hq W _ _ _ _ _ _ _ _ => (lossHeight_iff _ _).mpr ?_⟩
    exact fun Y _ => (W.V.finite_maximalDropsIn (h.finiteOptima q hq W.V) Y).subset (fun _ hx => hx.1)
  rintro ⟨ha,h⟩
  exact rationalPointTest_iff_loss.mpr ⟨ha,fun d q hq W z hf hr hn h₁ h₂ h₃ h₄ =>
    loss_of_height _ _ (h d q hq W z hf hr hn h₁ h₂ h₃ h₄)⟩

end
end ZilberPink.Coordinates.CMSweep
