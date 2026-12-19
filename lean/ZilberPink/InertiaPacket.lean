import ZilberPink.InertiaTrace
import ZilberPink.InertiaExistence
import ZilberPink.WeilResidueTests

/-!
# Matching every arithmetic peripheral reading at every precision
-/

namespace ZilberPink.Coordinates.AffineLine

open Function RiemannCover RiemannCover.Inertia Trace Trace.ShortWords
noncomputable section

variable {P : Finset ℂ} {x : Space P} {r : ℕ} (V : Variation (model P) r)

theorem exists_model_meridian (x : Space P) (b : Place) : ∃ d : (model P).Loops x, Meridian b (planeLoops x d) := by
  obtain ⟨a,ha⟩ := exists_meridian (planePoint x) b
  obtain ⟨d,rfl⟩ := (planeLoops_bijective x).2 a
  exact ⟨d,ha⟩

theorem peripheral_reading (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) (m : ℕ)
    {χ : (model P).LoopCompletion x → ZMod (2^m)}
    (hχ : χ ∈ reducedConjugates (V.integerPiMatrices x) (galoisAction hP hx) m) :
    ∃ σ : baseAut (planePoint x), ∀ b : Place, ∃ d : (model P).Loops x,
      Meridian (b.conjugate σ.val) (planeLoops x d) ∧
      ∀ a : (model P).Loops x, Meridian b (planeLoops x a) → ∀ n : ℕ,
        χ (eta _ (a^n)) = ((V.integerPiMatrices x (d^n)).trace : ZMod (2^m)) ∧
        |(V.integerPiMatrices x (d^n)).trace| ≤ (r:ℤ) := by
  obtain ⟨_,⟨g,rfl⟩,rfl⟩ := hχ
  refine ⟨extension g⁻¹,fun b => ?_⟩
  obtain ⟨d,hd⟩ := exists_model_meridian x (b.conjugate (extension g⁻¹).val)
  refine ⟨d,hd,fun a ha n => ⟨?_,?_⟩⟩
  · change PadicInt.toZModPow m (dyadicCharacter (V.integerPiMatrices x)
      (galoisAction hP hx g⁻¹ (eta _ (a^n)))) = _
    rw [dyadicCharacter_meridian V hP hx g⁻¹ ha hd n,map_intCast]
  rw [map_pow]
  exact trace_bound (growth_of_meridian V hd) n

end
end ZilberPink.Coordinates.AffineLine
