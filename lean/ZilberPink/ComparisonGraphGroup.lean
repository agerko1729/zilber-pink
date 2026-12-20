import ZilberPink.ComparisonAdjointDerivative

/-!
# A rational graph in block matrix coordinates

Inside the invertible frames, polynomial closure of the
graph still determines the output of a regular map.
-/

namespace ZilberPink.Coordinates.RegularHom

open MatrixWords HodgeSum
noncomputable section

variable {r s : ℕ} {G : Set (Mat r)} {φ : Mat r → Mat s}

def blockGraph (G : Set (Mat r)) (φ : Mat r → Mat s) : Set (Mat (r+s)) :=
  frameClosure ((fun T => block T (φ T)) '' G)

theorem rational_blockGraph (h : RegularHom G φ) (hG : RationalGroup G) : RationalGroup (blockGraph G φ) :=
  ((TensorExpr.standard.regularHom hG).sumMatrix h).rational_image_closure hG

theorem mem_blockGraph (h : RegularHom G φ) (hG : RationalGroup G) {A : Mat r} (ha : A ∈ G) :
    block A (φ A) ∈ blockGraph G φ :=
  ⟨((TensorExpr.standard.regularHom hG).sumMatrix h).det_ne hG ha,subset_affine _ ⟨A,ha,rfl⟩⟩

theorem of_mem_blockGraph (h : RegularHom G φ) (hG : RationalGroup G) {A : Mat r} {B : Mat s}
    (ha : A.det ≠ 0) (hb : block A B ∈ blockGraph G φ) : φ A = B := by
  ext i j
  obtain ⟨p,q,hq⟩ := h.regular i j
  let f := fun T : Mat (r+s) => secondMat T i j * eval (firstMat T) q + (-1:ℂ) * eval (firstMat T) p
  have hr (p : Pol r) : FrameRegular (fun T : Mat (r+s) => eval (firstMat T) p) :=
    FrameRegular.eval_polynomial (fun u : Fin r × Fin r => FrameRegular.entry (Fin.castAdd s u.1) (Fin.castAdd s u.2)) p
  have hf : FrameRegular f := ((FrameRegular.entry (Fin.natAdd r i) (Fin.natAdd r j)).mul (hr q)).add
    ((FrameRegular.const (-1)).mul (hr p))
  have he (X : Mat r) (Y : Mat s) : f (block X Y) = 0 ↔ Y i j * eval X q = eval X p := by
    simp only [f,firstMat_block,secondMat_block,neg_one_mul,← sub_eq_add_neg,sub_eq_zero]
  have h₀ : f (block A B) = 0 := by
    refine hf.zero_of_mem_closure ?_ ?_ hb
    · rintro _ ⟨T,hT,rfl⟩
      exact (h.mem_blockGraph hG hT).1
    rintro _ ⟨T,hT,rfl⟩
    obtain ⟨hn,ht⟩ := hq T (hG.det_ne hT)
    exact (he T _).mpr ((eq_div_iff hn).mp ht)
  exact (hq A ha).2.trans ((eq_div_iff (hq A ha).1).mpr ((he A B).mp h₀)).symm

end
end ZilberPink.Coordinates.RegularHom
