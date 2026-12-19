import ZilberPink.AOComplements
import ZilberPink.AOStabilizer

/-!
# Multiplicity-free restriction

If the restriction to a normal subgroup is semisimple
and distinct simple submodules are not isomorphic,
a finite-index overgroup fixes all subrepresentations.
-/

namespace ZilberPink.Arithmetic

open Set

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [Module.Finite R M]

theorem finite_submodule_of_multiplicity_free
    (h : ∀ U V : Submodule R M, IsSimpleModule R U → IsSimpleModule R V → Nonempty (U ≃ₗ[R] V) → U = V) :
    Finite (Submodule R M) := by
  obtain ⟨T, ht, he⟩ := exists_finite_module_types R M
  let S := {U : Submodule R M | IsSimpleModule R U}
  have hs : S ⊆ T := by
    intro U hu
    obtain ⟨V, hv, ⟨e⟩⟩ := he U
    have hV : IsSimpleModule R V := e.isSimpleModule_iff.mp hu
    rwa [h U V hu hV ⟨e⟩]
  refine finite_univ_iff.mp (((ht.subset hs).powerset.image sSup).subset fun U _ => ?_)
  exact ⟨_, fun _ hv => hv.1, IsSemisimpleModule.sSup_simples_le U⟩

variable {K Γ V : Type*} [Field K] [Group Γ] [AddCommGroup V] [Module K V]
    (ρ : Representation K Γ V) (N : Subgroup Γ) [N.Normal]

private def preimageRep (g : Γ) (U : Subrepresentation (ρ.comp N.subtype)) :
    Subrepresentation (ρ.comp N.subtype) where
  toSubmodule := U.toSubmodule.comap (ρ g)
  apply_mem_toSubmodule n x hx := by
    have ht := U.apply_mem_toSubmodule (conj N g n) hx
    change ρ (g * n.val * g⁻¹) (ρ g x) ∈ U.toSubmodule at ht
    change ρ g (ρ n.val x) ∈ U.toSubmodule
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul] at ht
    exact ht

private abbrev repAction : MulAction Γ (Subrepresentation (ρ.comp N.subtype)) where
  smul g U := preimageRep ρ N g⁻¹ U
  one_smul U := by
    apply Subrepresentation.toSubmodule_injective
    ext x
    change ρ (1 : Γ)⁻¹ x ∈ U.toSubmodule ↔ x ∈ U.toSubmodule
    rw [inv_one, map_one]
    rfl
  mul_smul g t U := by
    apply Subrepresentation.toSubmodule_injective
    ext x
    change ρ (g * t)⁻¹ x ∈ U.toSubmodule ↔ ρ t⁻¹ (ρ g⁻¹ x) ∈ U.toSubmodule
    rw [mul_inv_rev, map_mul]
    rfl

def subrepPermutation : Γ →* Equiv.Perm (Subrepresentation (ρ.comp N.subtype)) :=
  letI := repAction ρ N
  MulAction.toPermHom Γ (Subrepresentation (ρ.comp N.subtype))

theorem mem_subrepPermutation_ker {g : Γ} :
    g ∈ (subrepPermutation ρ N).ker ↔
      ∀ (U : Subrepresentation (ρ.comp N.subtype)) x, ρ g x ∈ U.toSubmodule ↔ x ∈ U.toSubmodule := by
  rw [← Subgroup.inv_mem_iff, MonoidHom.mem_ker]
  constructor
  · intro he U x
    have he' := Equiv.congr_fun he U
    change preimageRep ρ N g⁻¹⁻¹ U = U at he'
    rw [inv_inv] at he'
    change x ∈ (preimageRep ρ N g U).toSubmodule ↔ _
    rw [he']
  · intro he
    refine Equiv.ext fun U => ?_
    apply Subrepresentation.toSubmodule_injective
    ext x
    change ρ g⁻¹⁻¹ x ∈ U.toSubmodule ↔ x ∈ U.toSubmodule
    rw [inv_inv]
    exact he U x

theorem le_subrepPermutation : N ≤ (subrepPermutation ρ N).ker := by
  intro g hg
  refine (mem_subrepPermutation_ker ρ N).mpr fun U x =>
    ⟨fun hx => ?_, fun hx => U.apply_mem_toSubmodule ⟨g,hg⟩ hx⟩
  have he : ρ g⁻¹ (ρ g x) ∈ U.toSubmodule := U.apply_mem_toSubmodule ⟨g⁻¹,N.inv_mem hg⟩ hx
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at he
  exact he

open scoped MonoidAlgebra

variable {G : Type*} [Group G]

def MultiplicityFree (τ : Representation K G V) : Prop :=
  letI : Module K[G] V := Module.compHom V τ.asAlgebraHom.toRingHom
  ∀ U W : Submodule K[G] V, IsSimpleModule K[G] U →
    IsSimpleModule K[G] W → Nonempty (U ≃ₗ[K[G]] W) → U = W

theorem finite_subrepresentation (τ : Representation K G V)
    [FiniteDimensional K V] [τ.IsSemisimpleRepresentation] (h : MultiplicityFree τ) :
    Finite (Subrepresentation τ) := by
  letI : Module K[G] V := Module.compHom V τ.asAlgebraHom.toRingHom
  haveI : IsScalarTower K K[G] V := (inferInstance : IsScalarTower K K[G] τ.asModule)
  haveI : IsSemisimpleModule K[G] V :=
    τ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp inferInstance
  haveI : Module.Finite K[G] V := Module.Finite.of_restrictScalars_finite K _ _
  haveI : Finite (Submodule K[G] V) := finite_submodule_of_multiplicity_free h
  let e : Subrepresentation τ ≃o Submodule K[G] V := Subrepresentation.subrepresentationSubmoduleOrderIso
  exact Finite.of_injective e e.injective

theorem finiteIndex_subrepPermutation [FiniteDimensional K V]
    [Representation.IsSemisimpleRepresentation (ρ.comp N.subtype)]
    (h : MultiplicityFree (ρ.comp N.subtype)) : (subrepPermutation ρ N).ker.FiniteIndex := by
  haveI : Finite (Subrepresentation (ρ.comp N.subtype)) := finite_subrepresentation _ h
  infer_instance

end ZilberPink.Arithmetic
