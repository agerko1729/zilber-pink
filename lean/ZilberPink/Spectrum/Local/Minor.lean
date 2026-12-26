import ZilberPink.Spectrum.Local.Norms

/-!
# Two-leg tensors are classified by matrix rank

Choose independent rows spanning the row space. Independent
columns of the resulting matrix give a nonsingular minor.
The row coefficients construct the tensor from a shared label.
Inverting the minor recovers the shared label from the tensor.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {K : Type*} (A : Raw Bool K)

def matrixIndex : A.site false × A.site true ≃ A.Index where
  toFun p := Bool.rec p.1 p.2
  invFun x := (x false, x true)
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

def toMatrix : Matrix (A.site false) (A.site true) K :=
  fun i j => A.val (A.matrixIndex (i,j))

theorem toMatrix_apply (i : A.site false) (j : A.site true) :
    A.toMatrix i j = A.val (A.matrixIndex (i,j)) := rfl

@[simp] theorem toMatrix_val (x : A.Index) : A.toMatrix (x false) (x true) = A.val x :=
  congrArg A.val (A.matrixIndex.apply_symm_apply x)

variable [Field K]
open Matrix

private theorem select_rows {I J : Type} [Fintype I] [Fintype J] (T : Matrix I J K)
    (r : ℕ) (hr : T.rank = r) :
    ∃ u : Fin r ↪ I, LinearIndependent K (T.submatrix u id).row ∧
      ∀ i, ∃ L : Fin r → K, ∀ j, T i j = ∑ k, L k * T (u k) j := by
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range T.row)
  rw [← T.rank_eq_finrank_span_row,hr] at h
  obtain ⟨b,hb,hs,hi⟩ := h
  choose f hf using hb
  let u : Fin r ↪ I := ⟨f,fun i j he => hi.injective (by rw [← hf i,← hf j,he])⟩
  have he : (T.submatrix u id).row = b := funext hf
  refine ⟨u,he.symm ▸ hi,fun i => ?_⟩
  have hm : T.row i ∈ Submodule.span K (Set.range b) := by
    rw [hs]; exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨L,hL⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  rw [← he] at hL
  exact ⟨L,fun j => by simpa [Finset.sum_apply,smul_eq_mul] using congrFun hL.symm j⟩

theorem matrix_minor :
    ∃ (u : Fin A.toMatrix.rank ↪ A.site false) (v : Fin A.toMatrix.rank ↪ A.site true),
      (A.toMatrix.submatrix u v).det ≠ 0 := by
  obtain ⟨u,hu,_⟩ := select_rows A.toMatrix _ rfl
  let M := A.toMatrix.submatrix u id
  have hr : M.transpose.rank = A.toMatrix.rank := by rw [rank_transpose,hu.rank_matrix,Fintype.card_fin]
  obtain ⟨v,hv,_⟩ := select_rows M.transpose _ hr
  have hi : LinearIndependent K (A.toMatrix.submatrix u v).col := hv
  exact ⟨u,v,((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hi)).ne_zero⟩

private theorem from_label : A.Restr (diagonal A.toMatrix.rank) := by
  obtain ⟨u,_,h⟩ := select_rows A.toMatrix _ rfl
  choose l hl using h
  let m : ∀ i, A.site i → Fin A.toMatrix.rank → K :=
    Bool.rec l (fun j k => A.toMatrix (u k) j)
  refine ⟨m,fun x => ?_⟩
  change A.val x = (diagonal A.toMatrix.rank : Raw Bool K).eval (fun i => m i (x i))
  rw [eval_diagonal, ← A.toMatrix_val x, hl]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_bool,mul_comm]

open private diagonal_entry from ZilberPink.Spectrum.Semiring in
private theorem to_label : (diagonal A.toMatrix.rank).Restr A := by
  obtain ⟨u,v,h⟩ := A.matrix_minor
  let r := A.toMatrix.rank
  let M : Matrix (Fin r) (Fin r) K := A.toMatrix.submatrix u v
  let T : Raw Bool K := ⟨fun _ => Fin r,fun x => M (x false) (x true)⟩
  have ht : T.Restr A := by
    let b : ∀ i, Fin r → A.site i := Bool.rec (⇑u) (⇑v)
    refine restr_of_val b fun x => ?_
    rw [← A.toMatrix_val]
    rfl
  apply Restr.trans _ ht
  let m : Bool → Fin r → Fin r → K := Bool.rec (fun i j => M⁻¹ i j) (fun i j => if j=i then 1 else 0)
  refine ⟨m,fun x => ?_⟩
  change Bool → Fin r at x
  rw [← T.matrixIndex.sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.prod_bool]
  change _ = ∑ i : Fin r, ∑ j : Fin r, (if j=x true then 1 else 0)*M⁻¹ (x false) i*M i j
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change _ = (M⁻¹*M) (x false) (x true)
  rw [nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h),Matrix.one_apply]
  rw [← diagonal_entry (K := K) false]
  exact congrArg _ (funext fun i => by cases i <;> rfl)

theorem matrix_class : Tensor.ofRaw A = (A.toMatrix.rank : Tensor Bool K) :=
  (Tensor.eq_iff.mpr ⟨from_label A,to_label A⟩).trans (Tensor.diagonal A.toMatrix.rank)

theorem matrix_eval (f : Tensor Bool K →+* ℝ) : f (Tensor.ofRaw A) = A.toMatrix.rank := by
  rw [matrix_class,map_natCast]

end
end ZilberPink.Spectrum.Raw

/-! ## Local norms on tensor powers and matrix minors -/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

theorem LocalNorm.power (F : LocalNorm ι K) (A : Raw ι K) (n : ℕ) :
    F.norm (A.power n) = (F.norm A)^n := by
  have h {B C : Raw ι K} (e : B.Relabel C) : F.norm B = F.norm C := e.elim (F.reindex _ _)
  induction n with
  | zero => rw [h (Raw.Relabel.power_zero _), F.one, pow_zero]
  | succ n ih => rw [h (Raw.Relabel.power_succ _ _), F.times, ih, pow_succ]

theorem Raw.toMatrix_add (A : Raw Bool K) (u v : A.Index → K) :
    Raw.toMatrix {A with val := u+v} = Raw.toMatrix {A with val := u} + Raw.toMatrix {A with val := v} :=
  rfl

namespace LocalNorm
variable {r : ℕ}

theorem submatrix_le (F : LocalNorm Bool K) (A : Raw Bool K)
    (x : Fin r → A.site false) (y : Fin r → A.site true) (i j : Fin r) :
    F.a ((A.toMatrix.submatrix x y) i j) ≤ F.norm A :=
  F.entry_le A (A.matrixIndex (x i, y j))

theorem submatrix_sq_le (σ : K →+* ℂ) (A : Raw Bool K)
    (x : Fin r → A.site false) (y : Fin r → A.site true)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∑ i, ∑ j, ‖σ ((A.toMatrix.submatrix x y) i j)‖^2 ≤ (archimedean σ).norm A ^2 := by
  let e : Fin r × Fin r ↪ A.Index := (Function.Embedding.prodMap ⟨x,hx⟩ ⟨y,hy⟩).trans A.matrixIndex.toEmbedding
  have h : ∑ k ∈ Finset.univ.map e, ‖σ (A.val k)‖^2 ≤ ∑ k, ‖σ (A.val k)‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_map, Fintype.sum_prod_type] at h
  rw [archimedean_norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact h

end LocalNorm
end
end ZilberPink.Spectrum
