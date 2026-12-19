import ZilberPink.AOMultiplicity

/-!
# A commutative commutant implies multiplicity freeness

Every submodule of a semisimple module is the range of a
projection. If every endomorphism commutes with these
projections, it preserves every submodule. Extending a
submodule isomorphism and its inverse therefore identifies
the two submodules.
-/

namespace ZilberPink.Arithmetic

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsSemisimpleModule R M]

theorem submodule_eq_of_commutant (h : ∀ f g : Module.End R M, Commute f g)
    {U V : Submodule R M} (e : U ≃ₗ[R] V) : U = V := by
  have aux (U V : Submodule R M) (e : U ≃ₗ[R] V) : V ≤ U := by
    obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property U.subtype Subtype.val_injective LinearMap.id
    let q := U.subtype.comp p
    let f := V.subtype.comp (e.toLinearMap.comp p)
    intro x hx
    let y := e.symm ⟨x, hx⟩
    have hy : p y.val = y := LinearMap.congr_fun hp y
    have hq : q y.val = y.val := congrArg Subtype.val hy
    have hf : f y.val = x := by
      change (e (p y.val)).val = x
      rw [hy, show y = e.symm _ from rfl, e.apply_symm_apply]
    have hh : q (f y.val) = f (q y.val) := LinearMap.congr_fun (h q f).eq y.val
    rw [hq, hf] at hh
    rw [← hh]
    exact (p x).property
  exact le_antisymm (aux V U e.symm) (aux U V e)

open scoped MonoidAlgebra

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V)

theorem multiplicityFree_of_commutant [ρ.IsSemisimpleRepresentation]
    (h : ∀ A B : Module.End K V, (∀ g, Commute A (ρ g)) → (∀ g, Commute B (ρ g)) → Commute A B) :
    MultiplicityFree ρ := by
  letI : Module K[G] V := Module.compHom V ρ.asAlgebraHom.toRingHom
  haveI : IsScalarTower K K[G] V := (inferInstance : IsScalarTower K K[G] ρ.asModule)
  haveI : IsSemisimpleModule K[G] V :=
    ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp inferInstance
  have hc (A : Module.End K[G] V) (g : G) : Commute (A.restrictScalars K) (ρ g) := by
    refine LinearMap.ext fun x => ?_
    change A (ρ g x) = ρ g (A x)
    rw [← ρ.asAlgebraHom_of g]
    exact A.map_smul (MonoidAlgebra.of K G g) x
  have hd (A B : Module.End K[G] V) : Commute A B :=
    LinearMap.ext fun x => LinearMap.congr_fun (h _ _ (hc A) (hc B)).eq x
  change ∀ U W : Submodule K[G] V, IsSimpleModule K[G] U → IsSimpleModule K[G] W →
    Nonempty (U ≃ₗ[K[G]] W) → U = W
  rintro U W _ _ ⟨e⟩
  exact submodule_eq_of_commutant hd e

theorem matrix_multiplicityFree_of_commutant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : G →* Matrix ι ι K) [(matrixRep σ).IsSemisimpleRepresentation]
    (h : ∀ A B : Matrix ι ι K, (∀ g, Commute A (σ g)) → (∀ g, Commute B (σ g)) → Commute A B) :
    MultiplicityFree (matrixRep σ) := by
  apply multiplicityFree_of_commutant
  let e : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K) := Matrix.toLinAlgEquiv'
  intro A B ha hb
  obtain ⟨A, rfl⟩ := e.surjective A
  obtain ⟨B, rfl⟩ := e.surjective B
  have hf (T : Matrix ι ι K) (ht : ∀ g, Commute (e T) (matrixRep σ g)) (g : G) :
      Commute T (σ g) := by
    apply e.injective
    rw [map_mul, map_mul]
    exact (ht g).eq
  exact (h A B (hf _ ha) (hf _ hb)).map e

end ZilberPink.Arithmetic
