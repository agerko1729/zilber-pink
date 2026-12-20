import ZilberPink.BBTQuasiLocal
import ZilberPink.BBTLevelCoverFinite

/-!
# A finite proper modular parameter at every integral modular level of finite index
-/

namespace ZilberPink.Legendre.Modular

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts DomainQuotient
open scoped Matrix.Norms.Elementwise

theorem exists_quasi {Γ : Subgroup (RationalChange 2)} (hΓ : Γ ≤ level)
    (hi : Γ.relIndex level ≠ 0) :
    ∃ (j : DomainQuotient Γ (univ : Set UpperCharts.Flags) → ℂ) (P : Finset ℂ),
      IsProperMap j ∧ IsOpenMap j ∧ (∀ t, (j ⁻¹' {t}).Finite) ∧
      (∀ y, j y ∉ P → ∃ U ∈ 𝓝 y, InjOn j U) ∧ (∀ y, DomainQuotient.Holomorphic univ y j) := by
  classical
  let D : Set Flags := univ
  let f := reduce hΓ D
  let e := jLine (D := D) rfl
  have hD : Saturated level D := saturated_univ
  have hQ : ∀ a ∈ level, ∀ v u, pairing form (a.l.mulVec v) (a.l.mulVec u) = pairing form v u :=
    fun _ h => h.2
  have hj (C : D) : (e ∘ f) (DomainQuotient.project C) = frameJ C.val.val := rfl
  refine ⟨e ∘ f,{0,1728},e.isProperMap.comp (isProperMap_reduce hΓ D hQ hD hi),
    e.isOpenMap.comp (isOpenMap_reduce hΓ D hQ hD),?_,?_,?_⟩
  · intro t
    exact (finite_fiber_reduce hΓ D hQ hi (e.symm t)).subset
      (fun y hy => e.injective (hy.trans (e.apply_symm_apply t).symm))
  · intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hy
    exact injOn_frameJ hΓ (hD.local_of_le D hΓ) _ hj hy.1 hy.2
  · intro y
    obtain ⟨C,rfl⟩ := surjective_project y
    exact ⟨C,rfl,frameJ,analytic_frameJ C.val.property,Eventually.of_forall fun _ _ => rfl⟩

end
end ZilberPink.Legendre.Modular
