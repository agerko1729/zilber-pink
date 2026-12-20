import Mathlib.Data.Complex.Basic
import ZilberPink.MNRepresentation

/-!
# A matrix algebra spanned by a semisimple group representation

The double centralizer is exactly the complex linear
span of the group elements by Jacobson density.
-/

namespace ZilberPink.Arithmetic

open Matrix Set
noncomputable section

variable {r : ℕ} {G : Type} [Group G]
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "V" => Fin r → ℂ
variable (ρ : G →* Matrix (Fin r) (Fin r) ℂ)

theorem matrix_mem_span_of_commutant [(matrixRep ρ).IsSemisimpleRepresentation] (X : M)
    (h : ∀ Y : M, (∀ g, ρ g * Y = Y * ρ g) → X * Y = Y * X) : X ∈ Submodule.span ℂ (range ρ) := by
  classical
  let e : M ≃ₐ[ℂ] Module.End ℂ V := Matrix.toLinAlgEquiv'
  let A := spanAlgebra (matrixRep ρ)
  haveI : IsSemisimpleModule A V := semisimple_spanAlgebra (matrixRep ρ)
  have hc (K : Module.End A V) : ∀ v : V, e X (K v) = K (e X v) := by
    let L : Module.End ℂ V :=
      { toFun := K, map_add' := K.map_add,
        map_smul' := fun t v => K.map_smul (algebraMap ℂ A t) v }
    let Y := e.symm L
    have he : e Y = L := e.apply_symm_apply _
    have hy (g) : ρ g * Y = Y * ρ g := by
      apply e.injective
      rw [map_mul,map_mul,he]
      exact LinearMap.ext fun v => (K.map_smul (spanRep (matrixRep ρ) g) v).symm
    have hk := congrArg e (h Y hy)
    rw [map_mul,map_mul,he] at hk
    exact fun v => LinearMap.congr_fun hk v
  let K : Module.End (Module.End A V) V :=
    { toFun := e X, map_add' := (e X).map_add, map_smul' := hc }
  let b := Module.finBasis ℂ V
  obtain ⟨a,ha⟩ := jacobson_density (R := A) K (Finset.univ.image b)
  have he : e X = a.val := b.ext fun i => ha (b i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hk : e X ∈ (spanAlgebra (matrixRep ρ)).toSubmodule := he.symm ▸ a.property
  rw [spanAlgebra_eq,← show e.toLinearMap '' range ρ = range (matrixRep ρ) from (range_comp e ρ).symm,
    ← Submodule.map_span] at hk
  obtain ⟨Y,hY,hk⟩ := hk
  exact e.injective hk ▸ hY

end
end ZilberPink.Arithmetic
