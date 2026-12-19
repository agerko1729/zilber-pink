import ZilberPink.OPPlucker
import ZilberPink.OWDescent

/-!
# A simultaneous map on a diagram of subspaces

Represent each subspace by independent columns in a finite
direct sum of copies of one vector space. The alternating
scalar tests are equivalent to the existence of a common
invertible matrix carrying all subspaces to their conjugates.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {ι μ J : Type} {k : ℕ}

theorem pluckerLine_conjugate (σ : ArithmeticAut) (B : Matrix (μ × ι) (Fin k) ℂ) :
    pluckerLine (B.map σ) = conjugate σ (pluckerLine B) := pluckerLine_map B σ.toRingEquiv

theorem range_conjugate (σ : ArithmeticAut) (B : Matrix (μ × ι) (Fin k) ℂ) :
    ((B.map σ).mulVecLin.range : Set ((μ × ι) → ℂ)) =
      (fun x => σ ∘ x) '' (B.mulVecLin.range : Set ((μ × ι) → ℂ)) := by
  have he (v : Fin k → ℂ) : σ ∘ B.mulVec v = (B.map σ).mulVec (σ ∘ v) :=
    funext (σ.toRingEquiv.toRingHom.map_mulVec _ _)
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨_, ⟨σ.symm ∘ v, rfl⟩, ?_⟩
    change σ ∘ B.mulVec (σ.symm ∘ v) = (B.map σ).mulVec v
    rw [he, show σ ∘ (σ.symm ∘ v) = v from funext fun _ => σ.apply_symm_apply _]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨σ ∘ v, (he v).symm⟩

variable [Fintype ι] [DecidableEq ι]

theorem independent_columnsAct [Fintype μ] {B : Matrix (μ × ι) (Fin k) ℂ}
    (hB : LinearIndependent ℂ B.col) {A : Matrix ι ι ℂ} (hA : A.det ≠ 0) :
    LinearIndependent ℂ (columnsAct A B).col := by
  apply (pluckerLine_ne_zero_iff _).mp
  rw [pluckerLine_columnsAct]
  exact act_ne_zero _ A hA ((pluckerLine_ne_zero_iff _).mpr hB)

theorem lineMoves_plucker_iff [Fintype μ] {B C : Matrix (μ × ι) (Fin k) ℂ}
    (hB : LinearIndependent ℂ B.col) (hC : LinearIndependent ℂ C.col)
    {A : Matrix ι ι ℂ} (hA : A.det ≠ 0) :
    LineMoves (pluckerLine B) (pluckerLine C) A ↔
      B.mulVecLin.range.map (copyAction μ A) = C.mulVecLin.range := by
  rw [← range_columnsAct, Matrix.range_mulVecLin, Matrix.range_mulVecLin,
    eq_comm, Plucker.span_eq_iff hC (independent_columnsAct hB hA)]
  simp only [LineMoves, ← pluckerLine_columnsAct, pluckerLine_smul_iff]

theorem lineMoves_conjugate_plucker_iff [Fintype μ] (σ : ArithmeticAut)
    {B : Matrix (μ × ι) (Fin k) ℂ} (hB : LinearIndependent ℂ B.col)
    {A : Matrix ι ι ℂ} (hA : A.det ≠ 0) :
    LineMoves (pluckerLine B) (conjugate σ (pluckerLine B)) A ↔
      B.mulVecLin.range.map (copyAction μ A) = (B.map σ).mulVecLin.range := by
  rw [← pluckerLine_conjugate]
  apply lineMoves_plucker_iff hB _ hA
  rw [← pluckerLine_ne_zero_iff, pluckerLine_conjugate]
  exact conjugate_ne_zero σ ((pluckerLine_ne_zero_iff _).mpr hB)

variable {ν : J → Type} {d : J → ℕ} [∀ j, Fintype (ν j)]

theorem configurationRatios_plucker_iff_move (B : ∀ j, Matrix (ν j × ι) (Fin (d j)) ℂ)
    (hB : ∀ j, LinearIndependent ℂ (B j).col) :
    ConfigurationRatios (fun j => pluckerLine (B j)) ↔
      ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ ∀ j,
        (B j).mulVecLin.range.map (copyAction (ν j) A) = ((B j).map σ).mulVecLin.range := by
  rw [configurationRatios_iff_move _ (fun j => (pluckerLine_ne_zero_iff _).mpr (hB j))]
  constructor
  · intro h σ
    obtain ⟨A, hA, he⟩ := h σ
    exact ⟨A, hA, fun j => (lineMoves_conjugate_plucker_iff σ (hB j) hA).mp (he j)⟩
  · intro h σ
    obtain ⟨A, hA, he⟩ := h σ
    exact ⟨A, hA, fun j => (lineMoves_conjugate_plucker_iff σ (hB j) hA).mpr (he j)⟩

end

end ZilberPink.OrbitDescent
