import ZilberPink.ASCommute
import ZilberPink.AXField
import ZilberPink.AOMultiplicity
import ZilberPink.MLSmooth
import ZilberPink.AJSeparated
import ZilberPink.MLCoefficients

/-!
# Multiplicity one on the square

The loop representation is semisimple. Its commutant
is commutative by the two independent loop actions.
The same conclusion holds after dense coefficient comparison.
-/

/-!
## A commutative commutant implies multiplicity freeness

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

/-!
## Multiplicity freeness from the loop matrices

For an integral variation on a smooth irreducible base,
the complex representation is semisimple. It suffices
to test commutativity of its commutant on the actual
transports around loops.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

include hs in
theorem multiplicityFree_monodromy
    (h : ∀ A B : Mat r,
      (∀ γ : Path (M.point z) (M.point z), Commute A (V.transportChange γ).l) →
      (∀ γ : Path (M.point z) (M.point z), Commute B (V.transportChange γ).l) → Commute A B) :
    Arithmetic.MultiplicityFree (Arithmetic.matrixRep (V.monodromyMatrices z)) := by
  haveI := V.semisimple_monodromy hs z
  apply Arithmetic.matrix_multiplicityFree_of_commutant
  intro A B ha hb
  exact h A B (fun γ => ha ⟨_, γ, rfl⟩) (fun γ => hb ⟨_, γ, rfl⟩)

end ZilberPink.Coordinates.Variation

/-!
## Multiplicity freeness in a dense realization of the loops

Commutativity of the matrix commutant transfers between
characteristic-zero fields. Enlarging the matrix image
preserves commutativity of the commutant. Density supplies
semisimplicity by trace separation.
-/

namespace ZilberPink.Coordinates.Variation

open Arithmetic Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {G K : Type*} [Group G]

theorem commutativeCommutant_field [Field K] [CharZero K] (z : X)
    (h : ∀ A B : Mat r,
      (∀ γ : Path (M.point z) (M.point z), Commute A (V.transportChange γ).l) →
      (∀ γ : Path (M.point z) (M.point z), Commute B (V.transportChange γ).l) → Commute A B)
    (σ : G →* Square K r) (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ) :
    CommutativeCommutant σ := by
  have hc : CommutativeCommutant (fun j => (R j).map (Int.castRingHom ℂ)) := by
    intro A B ha hb
    simp only [hR] at ha hb
    exact h A B (fun γ => ha ⟨_, γ, rfl⟩) (fun γ => hb ⟨_, γ, rfl⟩)
  intro A B ha hb
  have he (T : Square K r) (ht : ∀ g, Commute T (σ g)) (j : V.monodromyGroup z) :
      Commute T ((R j).map (Int.castRingHom K)) := by
    obtain ⟨g, hg⟩ := hl (mem_range_self j)
    exact hg ▸ ht g
  exact CommutativeCommutant.change_field_int R hc A B (he A ha) (he B hb)

theorem multiplicityFree_dense [IrreducibleSpace X] [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    (hs : M.Smooth) (z : X)
    (h : ∀ A B : Mat r,
      (∀ γ : Path (M.point z) (M.point z), Commute A (V.transportChange γ).l) →
      (∀ γ : Path (M.point z) (M.point z), Commute B (V.transportChange γ).l) → Commute A B)
    (σ : G →* Square K r) (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom K))) :
    MultiplicityFree (matrixRep σ) := by
  haveI := ((V.integral_monodromy_trace_field hs z K R hR).of_dense hl hu).semisimple
  exact matrix_multiplicityFree_of_commutant σ (V.commutativeCommutant_field z h σ R hR hl)

end ZilberPink.Coordinates.Variation

/-! ## Application to the square -/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

theorem multiplicityFree : MultiplicityFree (matrixRep (D.sub.variation.monodromyMatrices ⟨z, z⟩)) :=
  D.sub.variation.multiplicityFree_monodromy (M.smooth_segre M hs hs) ⟨z, z⟩ D.commute

theorem multiplicityFree_field {G K : Type*} [Group G] [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    (σ : G →* Square K D.s) (R : D.sub.variation.monodromyGroup ⟨z, z⟩ → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom K))) :
    MultiplicityFree (matrixRep σ) :=
  D.sub.variation.multiplicityFree_dense (M.smooth_segre M hs hs) ⟨z, z⟩ D.commute σ R hR hl hu

end ZilberPink.Coordinates.Variation.SquareSpan
