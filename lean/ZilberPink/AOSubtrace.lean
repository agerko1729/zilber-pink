import ZilberPink.AOComplements

/-!
# Finitely many characters of subrepresentations

The characters of subrepresentations come from finitely
many isomorphism types over the algebra of the action.
-/

namespace ZilberPink.Arithmetic

open Set

variable {K G V W : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (ρ : Representation K G V)

noncomputable def repTrace (g : G) : K := LinearMap.trace K V (ρ g)

private noncomputable def embeddedSubmodule (σ : Representation K G W) (f : W →ₗ[K] V)
    (hf : ∀ g w, f (σ g w) = ρ g (f w)) : Submodule (spanAlgebra ρ) V where
  carrier := f.range
  zero_mem' := f.range.zero_mem
  add_mem' := f.range.add_mem
  smul_mem' A v hv := by
    have hA : A.val ∈ Submodule.span K (range ρ) := by rw [← spanAlgebra_eq]; exact A.property
    change A.val v ∈ f.range
    generalize A.val = B at hA ⊢
    induction hA using Submodule.span_induction with
    | mem _ hg =>
      obtain ⟨g, rfl⟩ := hg
      obtain ⟨w, rfl⟩ := hv
      exact ⟨σ g w, hf g w⟩
    | zero => exact f.range.zero_mem
    | add _ _ _ _ ha hb => exact f.range.add_mem ha hb
    | smul a _ _ hb => exact f.range.smul_mem a hb

private theorem trace_equiv (e : W ≃ₗ[K] V) (f : W →ₗ[K] W) (g : V →ₗ[K] V)
    (h : ∀ w, g (e w) = e (f w)) : LinearMap.trace K V g = LinearMap.trace K W f := by
  have he : g = e.conj f := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := e.surjective v
    change g (e w) = e (f (e.symm (e w)))
    rw [e.symm_apply_apply, h]
  rw [he, LinearMap.trace_conj']

variable [FiniteDimensional K V]

theorem finite_subtraces [ρ.IsSemisimpleRepresentation] :
    {χ : G → K | ∃ (σ : Representation K G W) (f : W →ₗ[K] V),
      Function.Injective f ∧ (∀ g w, f (σ g w) = ρ g (f w)) ∧ repTrace σ = χ}.Finite := by
  haveI : IsSemisimpleModule (spanAlgebra ρ) V := semisimple_spanAlgebra ρ
  haveI : Module.Finite (spanAlgebra ρ) V := Module.Finite.of_restrictScalars_finite K (spanAlgebra ρ) V
  obtain ⟨T, ht, h⟩ := exists_finite_module_types (spanAlgebra ρ) V
  let tr := fun (U : Submodule (spanAlgebra ρ) V) (g : G) => LinearMap.trace K U (Algebra.lsmul K K U (spanRep ρ g))
  refine (ht.image tr).subset ?_
  rintro _ ⟨σ, f, hi, hf, rfl⟩
  let S := embeddedSubmodule ρ σ f hf
  let a : W ≃ₗ[K] S := LinearEquiv.ofInjective f hi
  obtain ⟨U, hu, ⟨b⟩⟩ := h S
  let e := a.trans (b.restrictScalars K)
  haveI : SMulCommClass (spanAlgebra ρ) K U := ⟨fun T k v => Subtype.ext (T.val.map_smul k v.val)⟩
  refine ⟨U, hu, funext fun g => ?_⟩
  refine trace_equiv (V := U) (W := W) e (σ g) (Algebra.lsmul K K U (spanRep ρ g)) fun w => ?_
  exact (b.map_smul (spanRep ρ g) (a w)).symm.trans (congrArg b (Subtype.ext (hf g w).symm))

end ZilberPink.Arithmetic
