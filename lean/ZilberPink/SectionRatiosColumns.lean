import ZilberPink.PeriodSectionJetsSpace
import ZilberPink.OPFrame
import ZilberPink.OPLinear

/-!
# Choosing bases in prescribed algebraic subspaces

If a list of complex subspaces can supply the columns
of an invertible matrix and each is spanned by algebraic
vectors, the columns can all be chosen algebraic.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix OrbitDescent
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem AlgebraicSpace.exists_basis {W : I → Submodule ℂ (I → ℂ)}
    (h : ∀ i, AlgebraicSpace (W i)) (hd : A.det ≠ 0) (ha : ∀ i, A.col i ∈ W i) :
    ∃ B : Matrix I I ℂ, B.det ≠ 0 ∧ (∀ i, B.col i ∈ W i) ∧ ∀ i j, IsAlgebraic ℚ (B i j) := by
  have hg (S : Finset I) : ∃ B : Matrix I I ℂ, B.det ≠ 0 ∧ (∀ i, B.col i ∈ W i) ∧
      ∀ j ∈ S, ∀ i, IsAlgebraic ℚ (B i j) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨A,hd,ha,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨B,hB,hW,hs⟩ := ih
      have hv : ∃ v ∈ W j, (∀ i, IsAlgebraic ℚ (v i)) ∧ (B.updateCol j v).det ≠ 0 := by
        by_contra! hf
        let F := (LinearMap.proj j).comp B.cramer
        have ht : W j ≤ F.ker := by
          rw [← h j]
          exact Submodule.span_le.mpr fun v hv => hf v hv.1 hv.2
        have hu : (B.updateCol j (fun i => B i j)).det = 0 := ht (hW j)
        exact hB (by rwa [updateCol_eq_self] at hu)
      obtain ⟨v,hv,he,hn⟩ := hv
      refine ⟨_,hn,fun k => ?_,fun k hk i => ?_⟩
      · by_cases hl : k = j
        · subst k
          rwa [show (B.updateCol j v).col j = v from funext fun _ => updateCol_self]
        rw [show (B.updateCol j v).col k = B.col k from funext fun _ => updateCol_ne hl]
        exact hW k
      by_cases hl : k = j
      · rw [hl,updateCol_self]
        exact he i
      rw [updateCol_ne hl]
      exact hs k ((Finset.mem_insert.mp hk).resolve_left hl) i
  obtain ⟨B,hB,hW,hs⟩ := hg Finset.univ
  exact ⟨B,hB,hW,fun i j => hs j (Finset.mem_univ _) i⟩

variable {J : Type} {μ : J → Type} [∀ j, Fintype (μ j)] (W : ∀ j, Submodule ℂ (μ j × I → ℂ))

theorem ratios_iff_algebraicSpace : PluckerRatios W ↔ ∃ A : Matrix I I ℂ, A.det ≠ 0 ∧
    ∀ j, AlgebraicSpace ((W j).map (copyAction (μ j) A)) := by
  rw [pluckerRatios_iff_algebraic]
  constructor
  · rintro ⟨A,hA,ha⟩
    refine ⟨A,hA,fun j => ?_⟩
    obtain ⟨B,_,hb,he⟩ := ha j
    rw [← he,range_mulVecLin]
    apply le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1)
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Submodule.subset_span ⟨i,rfl⟩,fun k => hb k i⟩
  rintro ⟨A,hA,ha⟩
  refine ⟨A,hA,fun j => ?_⟩
  let V := (W j).map (copyAction (μ j) A)
  let S := {v | v ∈ V ∧ ∀ i, IsAlgebraic ℚ (v i)}
  have he : Submodule.span ℂ S = V := ha j
  have hd : Module.finrank ℂ V = Module.finrank ℂ (W j) :=
    (Submodule.equivMapOfInjective _ (copyAction_injective hA) (W j)).finrank_eq.symm
  have ht := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  rw [he,hd] at ht
  obtain ⟨b,hb,hV,hi⟩ := ht
  exact ⟨fun i k => b k i,hi,fun i k => (hb k).2 i,(range_mulVecLin _).trans hV⟩

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
