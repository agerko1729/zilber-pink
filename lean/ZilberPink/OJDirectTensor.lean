import ZilberPink.OJRational

/-!
# Wedge of the direct sum

A fixed integer matrix takes the tensor product of the
individual Plücker vectors to the Plücker vector of the
block frame. Each row is zero or has a single signed entry.
-/

namespace ZilberPink.OrbitDescent.Jet

open Matrix

noncomputable section

abbrev Rows (l r h : ℕ) := Fin (l*h) → Index l r
abbrev Choices (l r h : ℕ) := Fin l → Fin h → Fin r

variable {l r h : ℕ}

def inputWedge (a : Fin l → ℂ) (s : ℂ) (B : Frame r h) (v : Choices l r h) : ℂ :=
  ∏ i, Plucker.minors (B (a i * s)) (v i)

private def directMinor (a : Fin l → ℂ) (s : ℂ) (B : Frame r h) (t : Rows l r h) :
    Matrix (Fin (l*h)) (Fin (l*h)) ℂ :=
  fun i j => directColumn a s B (finProdFinEquiv.symm j) (t i)

private def aligned (t : Rows l r h) : Prop :=
  ∀ j, (t j).1 = (finProdFinEquiv.symm j : Index l h).1

private def pattern (t : Rows l r h) : Choices l r h :=
  fun i j => (t (finProdFinEquiv (i,j))).2

private theorem det_aligned {t : Rows l r h} (ht : aligned t)
    (a : Fin l → ℂ) (s : ℂ) (B : Frame r h) :
    (directMinor a s B t).det = inputWedge a s B (pattern t) := by
  let e : Fin h × Fin l ≃ Fin (l*h) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let C := fun i => (B (a i * s)).submatrix (pattern t i) id
  have he (i : Fin h) (j : Fin l) : e (i,j) = finProdFinEquiv (j,i) := rfl
  have hr (i : Fin h) (j : Fin l) : (t (e (i,j))).1 = j := by
    rw [ht, he, Equiv.symm_apply_apply]
  have hm : (directMinor a s B t).submatrix e e = blockDiagonal C := by
    ext ⟨i,j⟩ ⟨k,m⟩
    rw [submatrix_apply, directMinor, directColumn_apply, hr, he k m, Equiv.symm_apply_apply,
      blockDiagonal_apply']
    rfl
  rw [← det_submatrix_equiv_self e, hm, det_blockDiagonal]
  rfl

private theorem signed_row (t : Rows l r h) :
    ∃ c : Choices l r h → ℤ, ∀ (a : Fin l → ℂ) (s : ℂ) (B : Frame r h),
      ∑ v, (c v : ℂ) * inputWedge a s B v = plucker (directColumn a s B) t := by
  classical
  by_cases he : ∃ σ : Equiv.Perm (Fin (l*h)), aligned (t ∘ σ)
  · obtain ⟨σ,hs⟩ := he
    let c := fun v : Choices l r h => if v = pattern (t ∘ σ) then (Equiv.Perm.sign σ.symm : ℤ) else 0
    refine ⟨c,fun a s B => ?_⟩
    have h : (directMinor a s B (t ∘ σ)).submatrix σ.symm id = directMinor a s B t := by
      ext i j
      simp only [submatrix_apply, directMinor, Function.comp_apply, Equiv.apply_symm_apply, id_eq]
    change _ = (directMinor a s B t).det
    rw [← h, det_permute, det_aligned hs]
    simp [c,ite_mul]
  refine ⟨0,fun a s B => ?_⟩
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  change 0 = (directMinor a s B t).det
  rw [det_apply']
  symm
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hh : ¬ aligned (t ∘ σ) := fun h => he ⟨σ,h⟩
  unfold aligned at hh
  obtain ⟨j,hj⟩ := not_forall.mp hh
  have hz : directMinor a s B t (σ j) j = 0 := by
    rw [directMinor, directColumn_apply, if_neg (show (t (σ j)).1 ≠ _ from hj)]
  rw [Finset.prod_eq_zero (f := fun i => directMinor a s B t (σ i) i) (Finset.mem_univ j) hz, mul_zero]

theorem exists_direct_matrix (l r h : ℕ) :
    ∃ T : Matrix (Rows l r h) (Choices l r h) ℤ, ∀ (a : Fin l → ℂ) (s : ℂ) (B : Frame r h),
      (T.map (Int.castRingHom ℂ)).mulVec (inputWedge a s B) = plucker (directColumn a s B) := by
  choose T hT using fun t : Rows l r h => signed_row t
  exact ⟨T,fun a s B => funext fun t => hT t a s B⟩

end
end ZilberPink.OrbitDescent.Jet
