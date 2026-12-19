import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Wedge coordinates and ratios

Coordinates of the alternating tensor of a list are determinants
indexed by ordered rows. Replacing one column by a linear
combination multiplies the whole vector by the corresponding
coefficient.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {I J R S K : Type*} {l : ℕ}

def wedge [CommRing R] (u : I → J → R) (p : Fin l → I) (t : Fin l → J) : R :=
  Matrix.det (Matrix.of fun i j => u (p j) (t i))

theorem map_wedge [CommRing R] [CommRing S] (f : R →+* S)
    (u : I → J → R) (p : Fin l → I) : f ∘ wedge u p = wedge (fun i => f ∘ u i) p := by
  funext t
  exact f.map_det _

theorem wedge_update [CommRing R] (u : I → J → R) (p : Fin l → I)
    (j : I) (c : Fin l → R) (hc : ∑ i, c i • u (p i) = u j) (a : Fin l) :
    wedge u (Function.update p a j) = c a • wedge u p := by
  funext t
  let A : Matrix (Fin l) (Fin l) R := fun i k => u (p k) (t i)
  have he : Matrix.of (fun i k => u (Function.update p a j k) (t i)) =
      A.updateCol a (fun i => ∑ k, c k • A i k) := by
    ext i k
    by_cases hk : k = a
    · subst k
      simp only [Matrix.of_apply, Function.update_self, Matrix.updateCol_self]
      rw [← hc]
      simp only [Finset.sum_apply, Pi.smul_apply, A]
    · simp [hk, A]
  change (Matrix.of _).det = c a • A.det
  rw [he, Matrix.det_updateCol_sum]

variable [Field K] [Fintype J]

theorem wedge_ne_zero_iff (u : I → J → K) (p : Fin l → I) :
    wedge u p ≠ 0 ↔ LinearIndependent K (u ∘ p) := by
  classical
  let A : Matrix J (Fin l) K := fun i j => u (p j) i
  constructor
  · intro h
    obtain ⟨t, ht⟩ : ∃ t, wedge u p t ≠ 0 := by
      by_contra! he
      exact h (funext he)
    have hi := Matrix.linearIndependent_cols_of_det_ne_zero
      (show (A.submatrix t id).det ≠ 0 from ht)
    refine Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp hi c ?_
    funext i
    simpa [A, Matrix.col, Function.comp_def] using congrFun hc (t i)
  · intro h he
    have hA : LinearIndependent K A.transpose.row := h
    have hd : l ≤ Module.finrank K (Submodule.span K (Set.range A.row)) := by
      rw [← A.rank_eq_finrank_span_row, ← Matrix.rank_transpose, hA.rank_matrix, Fintype.card_fin]
    obtain ⟨b, hb, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
    choose t ht using fun j => hb (Fin.castLE hd j)
    have ht' : (A.submatrix t id).row = b ∘ Fin.castLE hd := funext ht
    have hr : LinearIndependent K (A.submatrix t id).row := by
      rw [ht']
      exact hi.comp _ (Fin.castLE_injective hd)
    have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hr
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero (congrFun he t)

end

end ZilberPink.OrbitDescent
