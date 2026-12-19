import ZilberPink.ODMoves

/-!
# A finite part determining the simultaneous stabilizer
-/

namespace ZilberPink.OrbitDescent

open MvPolynomial

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {μ ν : J → Type}
    [∀ j, Fintype (μ j)] [∀ j, DecidableEq (μ j)] (U : ∀ j, Copies ι (μ j) (ν j))

theorem finite_stabilizer_tests (hu : ∀ j, U j ≠ 0) : ∃ s : Finset J, ∀ A : Matrix ι ι ℂ,
    A.det ≠ 0 → (∀ j ∈ s, LineMoves (U j) (U j) A) → ∀ j, LineMoves (U j) (U j) A := by
  classical
  by_contra! hn
  let P := fun a : ι × ι → ℂ => eval a (parameter ι).det ≠ 0 ∧
    ∃ j, ¬ LineMoves (U j) (U j) (Matrix.of fun i k => a (i, k))
  obtain ⟨a, ⟨hd, j, hj⟩, h⟩ := simultaneous (fun j => lineTests (U j) (U j)) P (by
    intro s
    obtain ⟨A, ha, hs, j, hj⟩ := hn s
    let a := fun i : ι × ι => A i.1 i.2
    have hd : eval a (parameter ι).det ≠ 0 := by rw [eval_det]; exact ha
    exact ⟨a, ⟨hd, j, hj⟩, fun k hk => (lineMoves_iff _ _ a hd (hu k) (hu k)).mp (hs k hk)⟩)
  exact hj ((lineMoves_iff _ _ a hd (hu j) (hu j)).mpr (h j))

theorem finite_move_tests (hu : ∀ j, U j ≠ 0) :
    ∃ s : Finset J, ∀ (W : ∀ j, Copies ι (μ j) (ν j)) (A B : Matrix ι ι ℂ),
      A.det ≠ 0 → B.det ≠ 0 → (∀ j, LineMoves (U j) (W j) A) →
        (∀ j ∈ s, LineMoves (U j) (W j) B) → ∀ j, LineMoves (U j) (W j) B := by
  obtain ⟨s, hs⟩ := finite_stabilizer_tests U hu
  refine ⟨s, fun W A B ha hb ha' hb' j => ?_⟩
  have hi := isUnit_iff_ne_zero.mpr ha
  have hd : (A⁻¹ * B).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (A.isUnit_nonsing_inv_det hi).ne_zero hb
  have hh := hs _ hd (fun k hk => (hb' k hk).trans ((ha' k).symm ha)) j
  have he := hh.trans (ha' j)
  rwa [← mul_assoc, A.mul_nonsing_inv hi, one_mul] at he

end ZilberPink.OrbitDescent
