import ZilberPink.ABGIndex
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# A determinant bound for the dyadic orbit index

An independent estimate on the valuation of one
nonzero full minor bounds the enlargement index.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)
local notation "q" => finrank R E

def minor (e : Basis (Fin q) R (Dual R E)) (g : Fin q → Γ) : R :=
  (e.toMatrix (A.row ∘ g)).det

variable [Module.Free R E] [Module.Finite R E]

theorem index_le_of_minor (h : A.Separates) (e : Basis (Fin q) R (Dual R E)) (g : Fin q → Γ)
    (hne : A.minor e g ≠ 0) : A.embedding.range.toAddSubgroup.index ≤ 2^(A.minor e g).valuation := by
  have hr : finrank R A.rows = finrank R (Dual R E) :=
    (A.rows_finrank h).trans (finBasis R E).toDualEquiv.finrank_eq
  let b := Submodule.smithNormalFormBotBasis e hr
  let c := Submodule.smithNormalFormTopBasis e hr
  let a := Submodule.smithNormalFormCoeffs e hr
  have ha : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero e hr
  have he : ∀ i, (b i).val = a i • c i := Submodule.smithNormalFormBotBasis_def e hr
  have hd (x : A.rows) (i) : c.equivFun (A.rows.subtype x) i = a i * b.equivFun x i :=
    diagonal_of_basis (E := A.rows) A.rows.subtype b c a he x i
  have hidx := diagonal_index (E := A.rows) A.rows.subtype b.equivFun c.equivFun a ha hd
  rw [Submodule.range_subtype] at hidx
  have hm : c.toMatrix (A.row ∘ g) = Matrix.diagonal a * b.toMatrix (A.translated ∘ g) := by
    ext i j
    rw [Matrix.diagonal_mul,Basis.toMatrix_apply,Basis.toMatrix_apply]
    simpa only [Basis.equivFun_apply,Submodule.subtype_apply,translated,Function.comp_apply] using hd (A.translated (g j)) i
  have hmin : A.minor e g = (e.toMatrix c).det * ((∏ i, a i) * (b.toMatrix (A.translated ∘ g)).det) := by
    unfold minor
    rw [← e.toMatrix_mul_toMatrix c (A.row ∘ g),hm,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  let t := ∑ i, (a i).valuation
  have hp : (2 : R)^t ∣ ∏ i, a i := by
    rw [show (2 : R)^t = ∏ i, (2 : R)^(a i).valuation from (Finset.prod_pow_eq_pow_sum ..).symm]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => (digit_dvd _ (ha i) _).mpr dvd_rfl)
  have hv : t ≤ (A.minor e g).valuation := by
    apply (PadicInt.mem_span_pow_iff_le_valuation _ hne t).mp
    rw [Ideal.mem_span_singleton,hmin]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp _) _
  obtain ⟨_,h₁,h₂,_⟩ := A.exists_index h
  rw [h₂,← h₁,hidx.1]
  exact Nat.pow_le_pow_right (by decide) hv

end Action

end
end ZilberPink.DyadicOrbit
