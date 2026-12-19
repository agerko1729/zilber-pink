import ZilberPink.MNCharacters
import ZilberPink.RepresentationTrace

/-!
# Character rigidity for semisimple representations

The group need not be finite and the coefficient field need
not be algebraically closed.
-/

namespace ZilberPink.Arithmetic

open scoped MonoidAlgebra

variable {K G M N : Type*} [Field K] [Group G] [AddCommGroup M] [AddCommGroup N]
  [Module K M] [Module K N] (ρ : Representation K G M) (σ : Representation K G N)

variable [CharZero K] [Module.Finite K M] [Module.Finite K N]
  [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation]

/-- Equality of characters gives an intertwining isomorphism
over the same field. -/
theorem exists_intertwiner_of_trace
    (h : ∀ g, LinearMap.trace K M (ρ g) = LinearMap.trace K N (σ g)) :
    ∃ e : M ≃ₗ[K] N, ∀ g x, e (ρ g x) = σ g (e x) := by
  letI : Module K[G] M := Module.compHom M ρ.asAlgebraHom.toRingHom
  letI : Module K[G] N := Module.compHom N σ.asAlgebraHom.toRingHom
  haveI : IsScalarTower K K[G] M := (inferInstance : IsScalarTower K K[G] ρ.asModule)
  haveI : IsScalarTower K K[G] N := (inferInstance : IsScalarTower K K[G] σ.asModule)
  haveI : IsSemisimpleModule K[G] M :=
    ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp inferInstance
  haveI : IsSemisimpleModule K[G] N :=
    σ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp inferInstance
  have ht (a : K[G]) : LinearMap.trace K M (Algebra.lsmul K K M a) =
      LinearMap.trace K N (Algebra.lsmul K K N a) := by
    change LinearMap.trace K M (ρ.asAlgebraHom a) = LinearMap.trace K N (σ.asAlgebraHom a)
    induction a using MonoidAlgebra.induction_on with
    | hM g => rw [ρ.asAlgebraHom_of, σ.asAlgebraHom_of, h]
    | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | hsmul r a ha => rw [map_smul, map_smul, map_smul, map_smul, ha]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_action_trace K ht
  refine ⟨e.restrictScalars K, fun g x => ?_⟩
  rw [← ρ.asAlgebraHom_of g, ← σ.asAlgebraHom_of g]
  exact e.map_smul (MonoidAlgebra.of K G g) x

end ZilberPink.Arithmetic
