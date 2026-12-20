import ZilberPink.FirstMonodromyJet
import ZilberPink.FirstMonodromyGlue
import ZilberPink.InfinitesimalFramed

/-! Framed infinitesimal monodromy vanishes exactly when the infinitesimal
gauge equation has a single-valued solution with the prescribed initial value. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates PathCover Filter unitInterval Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A B : ℂ → Mat r} {P : Finset ℂ} {D : Set ℂ} {x y : D}

/-- The returned derivative of the frame is the initial frame derivative
times the returned fundamental matrix. -/
def LoopCriterion (D : Set ℂ) (A B : ℂ → Mat r) (x : D) (E : Mat r) : Prop :=
  ∀ (γ : Path x x) (p : I → Mat r × Mat r), Along (JetAt A B) γ p →
    p 0 = (1,E) → (p 1).2 = E * (p 1).1

theorem jet_return (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D)
    {γ : Path x y} {p : I → Mat r × Mat r} {E : Mat r}
    (hp : Along (JetAt A B) γ p) (h₀ : p 0 = (1,E)) :
    p 1 = ((linearTable ha).transport.move γ 1,
      (solutionTable ha hb).transport.move γ E * (linearTable ha).transport.move γ 1) := by
  have hu := (linearTable ha).endpoint hp.toLinear
  have hf := (solutionTable ha hb).endpoint hp.toSolution
  simp only [h₀,inv_one,mul_one] at hu hf
  rw [hu,hf,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hp.jet_det 1)),mul_one]

theorem loopCriterion_iff_fixed (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D)
    (x : D) (E : Mat r) :
    LoopCriterion D A B x E ↔ ∀ γ : Path x x, (solutionTable ha hb).transport.move γ E = E := by
  constructor
  · intro h γ
    obtain ⟨p,⟨hp,h₀⟩,_⟩ := exists_jet ha hb γ E
    have he := (solutionTable ha hb).endpoint hp.toSolution
    simpa only [h₀,h γ p hp h₀,inv_one,mul_one,mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hp.jet_det 1))] using he
  intro h γ p hp h₀
  rw [jet_return ha hb hp h₀,h γ]

theorem loopCriterion_iff_global [PathConnectedSpace D] (ho : IsOpen D)
    (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D) (x : D) (E : Mat r) :
    LoopCriterion D A B x E ↔ ∃ F, (∀ y ∈ D, SolvesAt A B F y) ∧ F x.val = E := by
  rw [loopCriterion_iff_fixed ha hb]
  let C := solutionTable ha hb
  constructor
  · intro he
    refine C.global ho E he fun z _ F G h hg => ?_
    unfold SolvesAt
    rw [h.self_of_nhds]
    exact hg.congr_of_eventuallyEq h
  rintro ⟨F,hF,h₀⟩ γ
  have h : Along (SolvesAt A B) γ (fun s => F (γ s).val) := fun t =>
    ⟨F,(ho.eventually_mem (γ t).property).mono hF,Eventually.of_forall fun _ => rfl⟩
  simpa only [γ.source,γ.target,h₀] using C.endpoint h

theorem framed_iff_loopCriterion (ha : AnalyticOnNhd ℂ A (punctured P))
    (hb : AnalyticOnNhd ℂ B (punctured P)) (x : punctured P) (E : Mat r) :
    Framed P A B x.val E ↔ LoopCriterion (punctured P) A B x E := by
  letI := pathConnected_punctured P
  exact (loopCriterion_iff_global (isOpen_punctured P) ha hb x E).symm

end
end ZilberPink.Fuchsian.Infinitesimal
