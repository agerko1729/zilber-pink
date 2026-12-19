import ZilberPink.DiskCoverMaps
import ZilberPink.DiskLiftMass

/-!
# Every tuple over a generic parameter occurs in the lifted field
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Affine
open FunctionField MvPolynomial
variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

variable {π : Fin n → Fin q} [Algebra (K n) (Ext E P)] [FiniteDimensional (K n) (Ext E P)]

theorem Projects.lift (h : Projects E P π) {v : Vec q} (hv : v ∈ PrimeChart.locus P)
    (φ : K n →+* ℂ) (hφ : ∀ p, φ (incl n p) = eval (v ∘ π) (cast n p)) :
    ∃ σ : Ext E P →+* ℂ, (∀ b, σ (algebraMap (K n) (Ext E P) b) = φ b) ∧
      (∀ a, σ (constants E P a) = (a:ℂ)) ∧ σ ∘ Affine.point E P = v := by
  letI : Algebra (ZPoly n) (Ring E P) := (proj E P π).toAlgebra
  letI : IsScalarTower (ZPoly n) (K n) (Ext E P) := IsScalarTower.of_algebraMap_eq (fun b =>
    (IsScalarTower.algebraMap_apply (ZPoly n) (Ring E P) (Ext E P) b).trans (h b).symm)
  obtain ⟨ψ,hψ⟩ := exists_ev E P hv
  have he (p : ZPoly n) : ψ.toRingHom (algebraMap _ _ p) = φ (algebraMap _ _ p) := by
    change ψ.toRingHom (proj E P π p) = φ (incl n p)
    rw [eval_proj,hφ,← hψ]
    rfl
  obtain ⟨σ,hσ,hs⟩ := exists_embedding (R:=ZPoly n) (L:=Ext E P) φ ψ.toRingHom he
  exact ⟨σ,hσ,fun a => (hs _).trans (ψ.commutes a),funext fun j => (hs _).trans (congrFun hψ j)⟩

open MeasureTheory in
theorem Projects.moment_lower [NumberField E] (h : Projects E P π)
    {M : Distribution n} (A : System M (Ext E P)) {U : Set (Vec n)} (C : Cutoff U)
    {T : Set (Vec q)} (hT : MeasurableSet T) (hl : ∀ z ∈ U, ∃ v ∈ PrimeChart.locus P ∩ T, v ∘ π = z) :
    (∫ z, C.f z ∂M.μ) / Module.finrank (K n) (Ext E P) ≤ A.moment (constants E P) (Affine.point E P) T C := by
  refine A.moment_lower (constants E P) (Affine.point E P) T C hT fun z hz φ hφ => ?_
  obtain ⟨v,⟨hv,ht⟩,rfl⟩ := hl z hz
  obtain ⟨σ,hσ,he,hy⟩ := Projects.lift E P h hv φ hφ
  exact ⟨σ,hσ,he,hy.symm ▸ ht⟩

end Affine
end FieldCover
end
end ZilberPink.Precision.DiskMoments
