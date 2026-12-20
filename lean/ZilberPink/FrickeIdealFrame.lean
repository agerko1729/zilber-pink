import ZilberPink.FrickeBlockDescription
import ZilberPink.FrickeSpinFrame

/-!
# Orthonormal coordinates and projections in a symmetric complex form
-/

namespace ZilberPink.Fuchsian.FrickeIdeal

open Coordinates Matrix Module Set
noncomputable section

variable {r s : ℕ} {B : LinearMap.BilinForm ℂ (Vec r)}

def Adapted (B : LinearMap.BilinForm ℂ (Vec r)) (E : ComplexEmbedding r s) : Prop :=
  ∀ i v, E.L.mulVec v i = B (E.A.col i) v

theorem exists_embedding (hs : B.IsSymm) (U : Submodule ℂ (Vec r))
    (hn : ∀ v ∈ U, (∀ w ∈ U, B v w = 0) → v = 0) :
    ∃ E : ComplexEmbedding r (finrank ℂ U), E.space = U ∧ Adapted B E := by
  let B' := B.restrict U
  have hs' : LinearMap.IsSymm B' := ⟨fun v w => hs.eq _ _⟩
  have hn' : B'.SeparatingLeft := by
    intro v hv
    exact Subtype.ext (hn _ v.property (fun w hw => hv ⟨w,hw⟩))
  letI : Invertible (2:ℂ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs'
  have h (i) := hb.not_isOrtho_basis_self_of_separatingLeft hn' i
  choose c hc using fun i => IsAlgClosed.exists_pow_nat_eq (B' (b i) (b i))⁻¹ (by decide : 0 < 2)
  let t := finrank ℂ U
  let A : Matrix (Fin r) (Fin t) ℂ := fun i j => (c j • (b j).val) i
  let f : Vec r →ₗ[ℂ] Vec t := LinearMap.pi fun j => B (A.col j)
  let L := LinearMap.toMatrix' f
  have hl (v i) : L.mulVec v i = B (A.col i) v := congrFun (LinearMap.toMatrix'_mulVec f v) i
  have ha : L*A = 1 := by
    apply Matrix.ext
    intro i j
    change L.mulVec (A.col j) i = _
    rw [hl]
    change B' (c i • b i) (c j • b j) = _
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    by_cases he : i = j
    · subst j
      rw [← mul_assoc,← pow_two,hc,inv_mul_cancel₀ (h i),one_apply_eq]
    rw [show B' (b i) (b j) = 0 from hb he,mul_zero,mul_zero,one_apply_ne he]
  let E : ComplexEmbedding r t := ⟨A,L,ha⟩
  refine ⟨E,Submodule.eq_of_le_of_finrank_eq ?_ ?_,fun i v => hl v i⟩
  · rw [ComplexEmbedding.space,range_mulVecLin,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact U.smul_mem _ (b i).property
  rw [ComplexEmbedding.space,LinearMap.finrank_range_of_inj E.leftInverse.injective,finrank_pi,Fintype.card_fin]

variable {E : ComplexEmbedding r s}

theorem Adapted.pair (h : Adapted B E) (v : Vec s) (w : Vec r) :
    B (E.A.mulVec v) w = v ⬝ᵥ E.L.mulVec w := by
  rw [mulVec_eq_sum,map_sum,LinearMap.sum_apply]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [op_smul_eq_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,h]
  rfl

theorem Adapted.orthogonal (h : Adapted B E) {T : Mat r} (ht : E.Preserves T)
    (hi : ∀ x y, B (T.mulVec x) (T.mulVec y) = B x y) :
    (E.l T).transpose*(E.l T) = 1 := by
  have he (i : Fin s) : E.A.mulVec ((E.l T).col i) = T.mulVec (E.A.col i) := by
    funext j
    exact congrFun (congrFun ht.symm j) i
  apply Matrix.ext
  intro i j
  change (E.l T).col i ⬝ᵥ (E.l T).col j = _
  rw [← E.leftInverse ((E.l T).col j),← h.pair,he,he,hi,← h]
  exact congrFun (congrFun E.left_inv i) j

end
end ZilberPink.Fuchsian.FrickeIdeal
