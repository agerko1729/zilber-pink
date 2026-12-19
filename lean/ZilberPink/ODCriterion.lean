import ZilberPink.ODIncidence
import ZilberPink.ODFactors
import ZilberPink.OWAlgebraic

/-!
# Descending a configuration from the scalar test

For each finite sublist form the tensor product of the
lines. Test ratios of proportional wedges of permuted
copies in each power of that product. Algebraicity of
these scalars forces one simultaneous change of basis
from the entire list to its field conjugate.
-/

namespace ZilberPink.OrbitDescent

variable {ι α β J : Type}

noncomputable def conjugate (σ : ArithmeticAut) (x : Copies ι α β) : Copies ι α β := fun j i => σ (x j i)

theorem conjugate_ne_zero (σ : ArithmeticAut) {x : Copies ι α β} (h : x ≠ 0) : conjugate σ x ≠ 0 := by
  intro hh
  apply h
  ext i j
  exact (map_eq_zero_iff σ σ.injective).mp (congrFun (congrFun hh i) j)

theorem repeated_conjugate (σ : ArithmeticAut) (x : Copies ι α β) (m : ℕ) :
    repeated m (conjugate σ x) = conjugate σ (repeated m x) :=
  joined_map (fun _ : Fin m => x) σ.toRingEquiv

variable [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β]

theorem exists_conjugate_move (x : Copies ι α β) (h : ∀ m, AlgebraicRatios (repeated m x)) (σ : ArithmeticAut) :
    ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ LineMoves x (conjugate σ x) A := by
  apply exists_move_of_span
  · intro m
    rw [repeated_conjugate]
    exact (h m).mem_span_power σ
  intro m
  rw [repeated_conjugate]
  exact (h m).mem_span_conjugate_power σ

variable {μ ν : J → Type} [∀ j, Fintype (μ j)] [∀ j, DecidableEq (μ j)] [∀ j, Fintype (ν j)]
    (U : ∀ j, Copies ι (μ j) (ν j))

def ConfigurationRatios : Prop :=
  ∀ (s : Finset J) (m : ℕ), AlgebraicRatios (repeated m (joined (fun j : s => U j)))

theorem exists_simultaneous_move (hu : ∀ j, U j ≠ 0) (h : ConfigurationRatios U) (σ : ArithmeticAut) :
    ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ ∀ j, LineMoves (U j) (conjugate σ (U j)) A := by
  classical
  have hy (j) := conjugate_ne_zero σ (hu j)
  refine simultaneous_lines U _ hu hy fun s => ?_
  let X := fun j : s => U j.val
  obtain ⟨A, ha, t, ht, he⟩ := exists_conjugate_move (joined X) (h s) σ
  refine ⟨A, ha, fun j hj => ?_⟩
  have hh : joined (fun k => act A (X k)) = t • joined (fun k => conjugate σ (X k)) := by
    rw [joined_act, he]
    exact congrArg (t • ·) (joined_map X σ.toRingEquiv).symm
  exact factors_of_joined _ _ (fun k : s => hy k.val) t ht hh ⟨j, hj⟩

end ZilberPink.OrbitDescent
