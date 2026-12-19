import ZilberPink.OPSubspaces
import ZilberPink.OPNormalized
import ZilberPink.ODFrame

/-!
# A single algebraic frame for a diagram of subspaces

The matrix changing the common ambient basis can have complex
entries. In the resulting coordinates every subspace has a
basis of columns with entries algebraic over the rationals.
-/

namespace ZilberPink.OrbitDescent

variable {ι μ J : Type} [Fintype ι] {k : ℕ}

theorem algebraicLine_plucker_iff [Fintype μ] {B : Matrix (μ × ι) (Fin k) ℂ}
    (hB : LinearIndependent ℂ B.col) :
    AlgebraicLine (pluckerLine B) ↔ AlgebraicColumns k B.mulVecLin.range := by
  rw [algebraicColumns_iff_minors hB]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, fun i => h (fun j => (i j).1) (fun j => (i j).2)⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, fun b i => h (fun j => (b j, i j))⟩

variable [DecidableEq ι] {ν : J → Type} {d : J → ℕ} [∀ j, Fintype (ν j)]

theorem configurationRatios_plucker_iff_algebraic (B : ∀ j, Matrix (ν j × ι) (Fin (d j)) ℂ)
    (hB : ∀ j, LinearIndependent ℂ (B j).col) :
    ConfigurationRatios (fun j => pluckerLine (B j)) ↔
      ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ ∀ j,
        AlgebraicColumns (d j) ((B j).mulVecLin.range.map (copyAction (ν j) A)) := by
  have he (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) (j : J) :
      AlgebraicLine (act A (pluckerLine (B j))) ↔
        AlgebraicColumns (d j) ((B j).mulVecLin.range.map (copyAction (ν j) A)) := by
    rw [← pluckerLine_columnsAct, algebraicLine_plucker_iff (independent_columnsAct (hB j) hA),
      range_columnsAct]
  rw [configurationRatios_iff_algebraic _ (fun j => (pluckerLine_ne_zero_iff _).mpr (hB j))]
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨A, hA, fun j => (he A hA j).mp (h j)⟩
  · rintro ⟨A, hA, h⟩
    exact ⟨A, hA, fun j => (he A hA j).mpr (h j)⟩

theorem pluckerRatios_iff_algebraic (W : ∀ j, Submodule ℂ ((ν j × ι) → ℂ)) :
    PluckerRatios W ↔ ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ ∀ j,
      AlgebraicColumns (Module.finrank ℂ (W j)) ((W j).map (copyAction (ν j) A)) := by
  choose B hi he using fun j => exists_column_basis (W j)
  rw [pluckerRatios_iff_basis W B hi he, configurationRatios_plucker_iff_algebraic B hi]
  simp only [he]

end ZilberPink.OrbitDescent
