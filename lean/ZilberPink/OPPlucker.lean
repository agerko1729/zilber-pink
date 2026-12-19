import ZilberPink.ODWord
import ZilberPink.OWWedge
import ZilberPink.Plucker

/-!
# Plücker coordinates for copies of a common ambient space

Separate the copy indices from the ambient basis indices in
each ordered minor. The same change of basis in every copy
acts by the tensor power on the ambient indices alone.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {μ ι : Type} {k : ℕ}

noncomputable def pluckerLine (B : Matrix (μ × ι) (Fin k) ℂ) : Copies ι (Fin k) (Fin k → μ) :=
  fun b t => Plucker.minors B (fun i => (b i, t i))

theorem pluckerLine_map (B : Matrix (μ × ι) (Fin k) ℂ) (σ : ℂ ≃+* ℂ) :
    pluckerLine (B.map σ) = fun j => σ ∘ pluckerLine B j := by
  ext b t
  exact (σ.map_det (B.submatrix (fun i => (b i, t i)) id)).symm

theorem pluckerLine_smul_iff (B C : Matrix (μ × ι) (Fin k) ℂ) (s : ℂ) :
    pluckerLine B = s • pluckerLine C ↔ Plucker.minors B = s • Plucker.minors C := by
  constructor
  · intro h
    funext t
    exact congrFun (congrFun h (fun i => (t i).1)) (fun i => (t i).2)
  · intro h
    ext b t
    exact congrFun h (fun i => (b i, t i))

theorem pluckerLine_ne_zero_iff [Fintype μ] [Fintype ι] (B : Matrix (μ × ι) (Fin k) ℂ) :
    pluckerLine B ≠ 0 ↔ LinearIndependent ℂ B.col := by
  have hh : pluckerLine B = 0 ↔ Plucker.minors B = 0 := by
    simpa only [zero_smul] using pluckerLine_smul_iff B B 0
  rw [ne_eq, hh]
  exact wedge_ne_zero_iff B.col id

variable [Fintype ι]

noncomputable def copyAction (μ : Type) (A : Matrix ι ι ℂ) :
    ((μ × ι) → ℂ) →ₗ[ℂ] ((μ × ι) → ℂ) where
  toFun x i := ∑ t, A i.2 t * x (i.1,t)
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a y := by ext i; simp [Finset.mul_sum, mul_left_comm]

noncomputable def columnsAct (A : Matrix ι ι ℂ) (B : Matrix (μ × ι) (Fin k) ℂ) :
    Matrix (μ × ι) (Fin k) ℂ :=
  fun i j => copyAction μ A (B.col j) i

theorem range_columnsAct (A : Matrix ι ι ℂ) (B : Matrix (μ × ι) (Fin k) ℂ) :
    (columnsAct A B).mulVecLin.range = B.mulVecLin.range.map (copyAction μ A) := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem det_by_rows (M : Matrix (Fin k) (Fin k) ℂ) :
    M.det = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem pluckerLine_columnsAct (A : Matrix ι ι ℂ) (B : Matrix (μ × ι) (Fin k) ℂ) :
    pluckerLine (columnsAct A B) = act A (pluckerLine B) := by
  ext b t
  change (Matrix.of fun i j => ∑ r, A (t i) r * B (b i,r) j).det =
    ∑ u : Fin k → ι, (∏ i, A (t i) (u i)) * (B.submatrix (fun i => (b i,u i)) id).det
  simp only [det_by_rows, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
    Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

end

end ZilberPink.OrbitDescent
