import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Clearing denominators by a single minor

Over a field choose columns from the generators spanning their image
and select independent rows. The corresponding minor clears the
denominators of all vectors in the field span simultaneously.
-/

namespace ZilberPink.Separation.Nilpotence

noncomputable section

open Matrix Module

variable {ι R K : Type*} [Fintype ι] [CommRing R] [Field K] (f : R →+* K)

lemma exists_basis_minor (G : Set (ι → R)) :
    ∃ k ≤ Fintype.card ι, ∃ (A : Matrix ι (Fin k) R) (t : Fin k → ι),
      (∀ j, A.col j ∈ G) ∧ (A.submatrix t id).det ≠ 0 ∧
        (A.map f).mulVecLin.range = Submodule.span K ((fun x => f ∘ x) '' G) := by
  classical
  let U := Submodule.span K ((fun x => f ∘ x) '' G)
  let k := finrank K U
  obtain ⟨c, hc, he, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K ((fun x => f ∘ x) '' G)
  choose b hb hb' using hc
  let A : Matrix ι (Fin k) R := fun i j => b j i
  let M := A.map f
  have hm : M.col = c := funext hb'
  have hh : M.mulVecLin.range = U := by rw [Matrix.range_mulVecLin, hm, he]
  have hr : M.rank = k := by rw [Matrix.rank, hh]
  have hk : k ≤ Fintype.card ι := hr ▸ M.rank_le_card_height
  have hd : k ≤ finrank K (Submodule.span K (Set.range M.row)) := by
    rw [← M.rank_eq_finrank_span_row, hr]
  obtain ⟨d, hrow, _, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.row)
  choose t ht using fun j => hrow (Fin.castLE hd j)
  have ht' : ((A.submatrix t id).map f).row = d ∘ Fin.castLE hd := funext ht
  have hi : LinearIndependent K ((A.submatrix t id).map f).row := by
    rw [ht']
    exact hind.comp _ (Fin.castLE_injective hd)
  have hu := linearIndependent_rows_iff_isUnit.mp hi
  refine ⟨k, hk, A, t, hb, ?_, hh⟩
  intro h
  apply ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  change (f.mapMatrix (A.submatrix t id)).det = 0
  rw [← f.map_det, h, map_zero]

omit [Fintype ι] in
lemma clear_minor (hf : Function.Injective f) {k : ℕ} (A : Matrix ι (Fin k) R)
    (t : Fin k → ι) (x : ι → R) (hx : f ∘ x ∈ (A.map f).mulVecLin.range) :
    (A.submatrix t id).det • x ∈ A.mulVecLin.range := by
  obtain ⟨b, hb⟩ := hx
  change (A.map f).mulVec b = f ∘ x at hb
  let M := A.submatrix t id
  let c := M.adjugate.mulVec (x ∘ t)
  have ht : (M.map f).mulVec b = f ∘ (x ∘ t) := congrArg (fun u => u ∘ t) hb
  have hc : f ∘ c = f M.det • b := by
    have he : f ∘ c = (f.mapMatrix M.adjugate).mulVec (f ∘ (x ∘ t)) :=
      funext (f.map_mulVec _ _)
    rw [he, f.map_adjugate, ← ht]
    change (M.map f).adjugate.mulVec ((M.map f).mulVec b) = _
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, f.map_det]
    rfl
  refine ⟨c, ?_⟩
  funext i
  apply hf
  change f (A.mulVec c i) = f (M.det * x i)
  rw [f.map_mulVec, hc, mulVec_smul, hb, map_mul]
  rfl

end

end ZilberPink.Separation.Nilpotence
