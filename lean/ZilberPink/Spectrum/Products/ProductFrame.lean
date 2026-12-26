import ZilberPink.Spectrum.Products.Rows
import ZilberPink.Spectrum.Products.Slice

/-!
# Products of register frames and rectangular slices

Pair the wire blocks and their local letters. Both the basis and
its dual factor on the product register. A rectangle of row slots
then has the dimension-weighted sum of the two original volumes.
See §B5 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Matrix Presentation
open scoped Kronecker
noncomputable section
variable {L M : Type}

namespace Complement
variable {κ : Type} {D E : κ → Type} {u : L ↪ ∀ j, D j} {v : M ↪ ∀ j, E j}

def productLabels (u : L ↪ ∀ j, D j) (v : M ↪ ∀ j, E j) : L × M ↪ ∀ j, D j × E j :=
  (u.prodMap v).trans (Equiv.arrowProdEquivProdArrow κ D E).symm.toEmbedding

private def split (Q : Blocks u) (R : Blocks v) :
    (Σ i : Q.β × R.β, ∀ j, Q.D i.1 j × R.D i.2 j) ≃
      (Σ i, ∀ j, Q.D i j) × (Σ k, ∀ j, R.D k j) where
  toFun z := (⟨z.1.1,fun j => (z.2 j).1⟩,⟨z.1.2,fun j => (z.2 j).2⟩)
  invFun z := ⟨(z.1.1,z.2.1),fun j => (z.1.2 j,z.2.2 j)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Blocks.product (Q : Blocks u) (R : Blocks v) : Blocks (productLabels u v) where
  β := Q.β × R.β
  D i j := Q.D i.1 j × R.D i.2 j
  rows := (split Q R).trans (Q.rows.prodCongr R.rows)
  code i j z := (Q.code i.1 j z.1,R.code i.2 j z.2)
  word i x := by
    funext j
    exact congrArg₂ Prod.mk (congrFun (Q.word i.1 (fun k => (x k).1)) j)
      (congrFun (R.word i.2 (fun k => (x k).2)) j)

variable [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]
    (Q : Frame D L) (R : Frame E M)

def Frame.product : Frame (fun j => D j × E j) (L × M) where
  G := Q.G ⊗ₖ R.G
  det := by rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ Q.det) (pow_ne_zero _ R.det)
  u := productLabels Q.u R.u
  T := Q.T.product R.T

theorem Frame.product_log_det :
    Real.log ‖(Q.product R).G.det‖ =
      Fintype.card M * Real.log ‖Q.G.det‖ + Fintype.card L * Real.log ‖R.G.det‖ := by
  change Real.log ‖(Q.G ⊗ₖ R.G).det‖ = _
  rw [det_kronecker,norm_mul,norm_pow,norm_pow,Real.log_mul
    (pow_ne_zero _ (norm_ne_zero_iff.mpr Q.det)) (pow_ne_zero _ (norm_ne_zero_iff.mpr R.det)),
    Real.log_pow,Real.log_pow]

variable [Fintype κ]

private theorem product_basis (A : Matrix L L ℂ) (B : Matrix M M ℂ) :
    (A ⊗ₖ B) * labels (Q.product R).u = productRows (A * labels Q.u) (B * labels R.u) := by
  classical
  let e := Equiv.arrowProdEquivProdArrow κ D E
  have hl : labels (Q.product R).u = productRows (labels Q.u) (labels R.u) := by
    ext ⟨i,k⟩ z
    have he : z = (Q.product R).u (i,k) ↔
        (fun j => (z j).1) = Q.u i ∧ (fun j => (z j).2) = R.u k := by
      change z = e.symm (Q.u i,R.u k) ↔ _
      rw [e.eq_symm_apply,Prod.ext_iff]
      rfl
    simp only [labels,productRows,he,ite_and,ite_mul,one_mul,zero_mul]
  rw [hl]
  change ((A ⊗ₖ B) * (labels Q.u ⊗ₖ labels R.u)).submatrix id e = _
  rw [← mul_kronecker_mul]
  rfl

theorem Frame.product_rows : (Q.product R).rows = productRows Q.rows R.rows :=
  product_basis Q R Q.G R.G

theorem Frame.product_dual : (Q.product R).dual = productRows Q.dual R.dual := by
  have he : (Q.product R).G⁻¹ = Q.G⁻¹ ⊗ₖ R.G⁻¹ := by
    apply inv_eq_right_inv
    change (Q.G ⊗ₖ R.G) * (Q.G⁻¹ ⊗ₖ R.G⁻¹) = 1
    rw [← mul_kronecker_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr Q.det),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr R.det),one_kronecker_one]
  rw [dual,he]
  exact product_basis Q R Q.G⁻¹ᵀ R.G⁻¹ᵀ

end Complement

namespace Presentation.Data
variable (P : Data) {D E : P.κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    [Fintype L] [Fintype M]

open private Adelic.Evaluation.weighted_product from ZilberPink.Spectrum.Products.Rows in
theorem slice_rectangle (A : Matrix L (∀ j, D j) ℂ) (B : Matrix M (∀ j, E j) ℂ)
    (hA : Full A) (hB : Full B) (s : Finset L) (t : Finset M) :
    P.slice (productRows A B) (s ×ˢ t) = t.card * P.slice A s + s.card * P.slice B t := by
  let X := A.submatrix (Subtype.val : s → L) id
  let Y := B.submatrix (Subtype.val : t → M) id
  change P.rowVolume ((productRows X Y).submatrix (Equiv.Finset.prod s t) id) =
    t.card * P.rowVolume X + s.card * P.rowVolume Y
  rw [P.rowVolume_submatrix]
  unfold rowVolume
  rw [Adelic.Evaluation.weighted_product P.eval P.positive P.nonneg P.pair P.h P.place X Y
    (hA.submatrix Subtype.val_injective) (hB.submatrix Subtype.val_injective)]
  simp only [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
  ring

end Presentation.Data
end
end ZilberPink.Spectrum
