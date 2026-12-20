import ZilberPink.FlatFormVariation
import ZilberPink.PlaneConjugateEnds

/-!
# The dual of a system with logarithmic ends
-/

namespace ZilberPink.Fuchsian.FlatForm

open Coordinates Filter Matrix Function
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {p : ℂ}

private def trans (r : ℕ) : Mat r →L[ℂ] Mat r := LinearMap.toContinuousLinearMap
  { toFun := transpose, map_add' := transpose_add, map_smul' := fun _ _ => rfl }

private theorem mero_trans (h : MeromorphicAt A p) : MeromorphicAt (fun t => (A t).transpose) p := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,((trans r).analyticAt _).comp hn⟩

theorem log_dual (h : LogFrameAt A p) : LogFrameAt (dual A) p := by
  obtain ⟨C,T,K,hc,hd,he⟩ := h
  obtain ⟨L,hL,hL'⟩ := (trans r).bound
  refine ⟨fun z => ((C z)⁻¹).transpose,dual T,L*K,mero_trans hd,?_,?_⟩
  · refine (mero_trans hc).congr ?_
    filter_upwards [he] with t ht
    rw [← transpose_nonsing_inv,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1)]
  filter_upwards [he] with t ht
  have hu := isUnit_iff_ne_zero.mpr ht.1
  have hi : HasDerivAt (fun z => (C z)⁻¹) (A t * (C t)⁻¹ - (C t)⁻¹ * T t) t := by
    apply (inverse_derivative ht.2.1 ht.1).congr_deriv
    simp only [neg_mul,mul_sub,sub_mul,mul_assoc,mul_nonsing_inv _ hu,mul_one,nonsing_inv_mul_cancel_left _ _ hu]
    abel
  refine ⟨by rw [det_transpose];exact ((C t).isUnit_nonsing_inv_det hu).ne_zero,?_,?_⟩
  · apply ((trans r).hasFDerivAt.comp_hasDerivAt t hi).congr_deriv
    change (A t * (C t)⁻¹ - (C t)⁻¹ * T t).transpose = _
    simp only [dual,transpose_sub,transpose_mul,mul_neg,neg_mul]
    abel
  rw [dual,norm_neg]
  exact (mul_le_mul_of_nonneg_left (hL' _) (norm_nonneg _)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left ht.2.2 hL.le))

theorem dual_ends (h : LogarithmicEnds P A) : LogarithmicEnds P (dual A) := by
  have he : atInfinity (dual A) = dual (atInfinity A) := funext fun z => ((-(trans r)).map_smul _ _).symm
  exact ⟨fun p hp => log_dual (h.finite p hp),he.symm ▸ log_dual h.infinite⟩

theorem conjugate_dual (σ : ArithmeticAut) (A : ℂ → Mat r) :
    conjugate σ (dual A) = dual (conjugate σ A) :=
  funext fun _ => Matrix.ext fun _ _ => map_neg σ _

theorem conjugate_form {V : Variation (AffineLine.model P) r} (R : Realization V A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A) (σ : ArithmeticAut) :
    Horizontal P (conjugate σ A) (dual (conjugate σ A)) (conjugate σ (form R)) := by
  rw [← conjugate_dual]
  have h : Horizontal P A (dual A) (form R) := horizontal R
  exact h.conjugated (h.regular_of_logarithmicEnds ha (dual_ends ha)) hp σ

end
end ZilberPink.Fuchsian.FlatForm
