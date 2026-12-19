import ZilberPink.OPDiagram

/-!
# Independence from the chosen column bases

Every subspace of a finite sum of copies has a Plücker
presentation. The scalar criterion on a diagram of such
presentations is independent of all choices of bases.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {ι : Type} [Fintype ι]

theorem exists_column_basis (W : Submodule ℂ (ι → ℂ)) :
    ∃ B : Matrix ι (Fin (Module.finrank ℂ W)) ℂ, LinearIndependent ℂ B.col ∧ B.mulVecLin.range = W := by
  have h := Submodule.exists_fun_fin_finrank_span_eq ℂ (W : Set (ι → ℂ))
  rw [Submodule.span_eq] at h
  obtain ⟨b, _, he, hi⟩ := h
  exact ⟨fun i j => b j i, hi, (Matrix.range_mulVecLin _).trans he⟩

variable [DecidableEq ι] {J : Type} {ν : J → Type} [∀ j, Fintype (ν j)]
    (W : ∀ j, Submodule ℂ ((ν j × ι) → ℂ))

def PluckerRatios : Prop :=
  ∃ B : ∀ j, Matrix (ν j × ι) (Fin (Module.finrank ℂ (W j))) ℂ,
    (∀ j, LinearIndependent ℂ (B j).col) ∧ (∀ j, (B j).mulVecLin.range = W j) ∧
      ConfigurationRatios (fun j => pluckerLine (B j))

def MovesSpaces (σ : ArithmeticAut) (A : Matrix ι ι ℂ) : Prop :=
  ∀ j, ((W j).map (copyAction (ν j) A) : Set ((ν j × ι) → ℂ)) =
    (fun x => σ ∘ x) '' (W j : Set ((ν j × ι) → ℂ))

private lemma ratios_iff_move {d : J → ℕ} (B : ∀ j, Matrix (ν j × ι) (Fin (d j)) ℂ)
    (hi : ∀ j, LinearIndependent ℂ (B j).col) (he : ∀ j, (B j).mulVecLin.range = W j) :
    ConfigurationRatios (fun j => pluckerLine (B j)) ↔
      ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ MovesSpaces W σ A := by
  rw [configurationRatios_plucker_iff_move B hi]
  constructor
  · intro h σ
    obtain ⟨A, hA, hB⟩ := h σ
    refine ⟨A, hA, fun j => ?_⟩
    rw [← he j, hB j, range_conjugate]
  · intro h σ
    obtain ⟨A, hA, hB⟩ := h σ
    refine ⟨A, hA, fun j => ?_⟩
    apply SetLike.coe_injective
    rw [range_conjugate, he j]
    exact hB j

theorem pluckerRatios_iff_move :
    PluckerRatios W ↔ ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ MovesSpaces W σ A := by
  constructor
  · rintro ⟨B, hi, he, hr⟩
    exact (ratios_iff_move W B hi he).mp hr
  · intro h
    choose B hi he using fun j => exists_column_basis (W j)
    exact ⟨B, hi, he, (ratios_iff_move W B hi he).mpr h⟩

theorem pluckerRatios_iff_basis {d : J → ℕ} (B : ∀ j, Matrix (ν j × ι) (Fin (d j)) ℂ)
    (hi : ∀ j, LinearIndependent ℂ (B j).col) (he : ∀ j, (B j).mulVecLin.range = W j) :
    PluckerRatios W ↔ ConfigurationRatios (fun j => pluckerLine (B j)) :=
  (pluckerRatios_iff_move W).trans (ratios_iff_move W B hi he).symm

end

end ZilberPink.OrbitDescent
