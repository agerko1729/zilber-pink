import ZilberPink.MotionNormalizedUniversal
import ZilberPink.MotionSpectrumFixed
import ZilberPink.ConjugateBelyiReduction
import ZilberPink.ConjugateClosureFinite
import ZilberPink.ABKLine

/-!
# What remains of the universal omission test after normalization
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

theorem omissionTest_of_card_le_one (h : P.card ≤ 1) : OmissionTest P := by
  apply (omissionTest_iff_all P).mpr
  intro r V
  let x := defaultMark P
  have hf := closure_finite (V.finite_monodromy_of_period_zero (smooth P)
    (constantPeriods_of_card_le_one h V) (of x.val x.property))
  have ht : CountableTraces V x := by
    intro A d C hn g
    exact ⟨_,(hf.image Matrix.trace).countable,fun σ y e hy _ _ => ⟨_,moved_mem C hn σ e hy g,rfl⟩⟩
  exact ht.omitsDisks

theorem omissionTest_of_algebraic (h : ThreePointConnections) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) : OmissionTest P :=
  (omissionTest_iff_all P).mpr fun _ V =>
    (arithmetic_iff_omissions hp (defaultMark_algebraic P)).mp (h.arithmetic hp V)

theorem omissionTest_zero_one : OmissionTest {0,1} ↔ ThreePointConnections :=
  ⟨fun h W => (arithmetic_iff_omissions algebraic_zero_one (defaultMark_algebraic _)).mpr (h.omits W.V _),
    fun h => omissionTest_of_algebraic h algebraic_zero_one⟩

/-- Two punctures already give the full three-point connection test.
Full arithmetic matching on this base holds unconditionally. -/
theorem omissionTest_iff_threePoint (hp : P.card = 2) : OmissionTest P ↔ ThreePointConnections := by
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hp
  rw [omissionTest_iff_normalized _ huv,show AffineLine.normalized u v {u,v} = {0,1} by
    simp [AffineLine.normalized,sub_ne_zero.mpr huv.symm],omissionTest_zero_one]

theorem all_omissions_iff_normalized :
    (∀ P : Finset ℂ, OmissionTest P) ↔ ∀ P : Finset ℂ, 0 ∈ P → 1 ∈ P → OmissionTest P := by
  refine ⟨fun h P _ _ => h P,fun h P => ?_⟩
  rcases le_or_gt P.card 1 with ht|ht
  · exact omissionTest_of_card_le_one ht
  obtain ⟨u,hu,v,hv,he⟩ := Finset.one_lt_card.mp ht
  refine (omissionTest_iff_normalized P he).mpr (h _ ?_ ?_)
  · exact Finset.mem_image.mpr ⟨u,hu,by simp⟩
  exact Finset.mem_image.mpr ⟨v,hv,div_self (sub_ne_zero.mpr he.symm)⟩

theorem all_omissions_iff_threePoint_and_normalized :
    (∀ P : Finset ℂ, OmissionTest P) ↔ ThreePointConnections ∧
      ∀ P : Finset ℂ, 0 ∈ P → 1 ∈ P → 3 ≤ P.card → (∃ u ∈ P, ¬ IsAlgebraic ℚ u) → OmissionTest P := by
  refine ⟨fun h => ⟨omissionTest_zero_one.mp (h _),fun P _ _ _ _ => h P⟩,fun ⟨ht,hh⟩ => ?_⟩
  apply all_omissions_iff_normalized.mpr
  intro P h₀ h₁
  by_cases hn : 3 ≤ P.card
  · by_cases ha : ∃ u ∈ P, ¬ IsAlgebraic ℚ u
    · exact hh P h₀ h₁ hn ha
    push Not at ha
    exact omissionTest_of_algebraic ht ha
  have hd : 1 < P.card := Finset.one_lt_card.mpr ⟨0,h₀,1,h₁,zero_ne_one⟩
  exact (omissionTest_iff_threePoint (by omega)).mpr ht

end
end ZilberPink.ScottMotion
