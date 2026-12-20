import ZilberPink.RealSamplingPiece
import ZilberPink.ABDScale

/-!
# Finitely many components of a real basic set over the algebraic numbers

If no finite collection of points met every component, choose at stage
n a component missing the finite box of arithmetic cost n. Sampling
these components at scale n contradicts that choice.
-/

namespace ZilberPink.Precision.RealSampling

open Coordinates Filter Set Separation MvPolynomial
noncomputable section
variable {n : ℕ}

theorem exists_finite_component_reps (E G P : Finset (JetRing n))
    (he : ∀ p ∈ E, ∀ a, IsAlgebraic ℚ (p.coeff a))
    (hg : ∀ p ∈ G, ∀ a, IsAlgebraic ℚ (p.coeff a))
    (hp : ∀ p ∈ P, ∀ a, IsAlgebraic ℚ (p.coeff a)) :
    ∃ F : Set (Vec n), F.Finite ∧ ∀ x ∈ piece id E G P,
      ∃ y ∈ F, y ∈ connectedComponentIn (piece id E G P) x := by
  let F := fun k => {x : Vec n | ∀ i, (C (x i) : JetRing 1) ∈ tests (Fin 1) k}
  have hi : Function.Injective (C : ℂ → JetRing 1) := by
    intro a b heq
    simpa using congrArg (eval 0) heq
  have hF (k) : (F k).Finite :=
    Set.Finite.pi' fun _ => (tests_finite (Fin 1) k).preimage hi.injOn
  by_contra! hn
  choose x hx hmiss using fun k => hn (F k) (hF k)
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : Tendsto id (L : Filter ℕ) atTop := tendsto_id.mono_left (Ultrafilter.of_le _)
  have hf : PolynomialMap L id (fun _ => (id : Vec n → Vec n)) :=
    fun i => ⟨fun _ => X i,lowHeight_X hu i,fun _ w => (eval_X _).symm⟩
  have hl (T : Finset (JetRing n)) (ht : ∀ p ∈ T, ∀ a, IsAlgebraic ℚ (p.coeff a)) :
      LowHeightList L id (fun _ => T) := by
    obtain ⟨k,hk⟩ := exists_finite_test_budget T ht
    exact lowHeightList_of_tests hu (subpower_const hu k) (.of_forall fun _ => hk)
  obtain ⟨y,hy,hc⟩ := exists_component_sample hu hf (hl E he) (hl G hg) (hl P hp)
    (.of_forall hx)
  have hh : ∀ᶠ k in (L : Filter ℕ), y k ∈ F k :=
    eventually_all.mpr fun i => (hy.coeff (I := Fin 1) i).eventually_tests
  obtain ⟨k,h₁,h₂⟩ := (hh.and hc).exists
  exact hmiss k (y k) h₁ h₂
end
end ZilberPink.Precision.RealSampling
