import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Combining two generic values

Maps to fields with the same kernel agree after embeddings
into a common field. The tensor product over the common
domain is nonzero.
-/

namespace ZilberPink.OrbitDescent

open scoped TensorProduct

variable {R A B : Type} [CommRing R] [Field A] [Field B]

theorem exists_common_field (a : R →+* A) (b : R →+* B) (h : RingHom.ker a = RingHom.ker b) :
    ∃ (F : Type) (_ : Field F) (f : A →+* F) (g : B →+* F), f.comp a = g.comp b := by
  let I := RingHom.ker a
  let S := R ⧸ I
  have ha (x : R) (hx : x ∈ I) : a x = 0 := hx
  have hb (x : R) (hx : x ∈ I) : b x = 0 := by
    change x ∈ RingHom.ker b
    rwa [← h]
  let u := Ideal.Quotient.lift I a ha
  let v := Ideal.Quotient.lift I b hb
  letI : Algebra S A := u.toAlgebra
  letI : Algebra S B := v.toAlgebra
  let P := A ⊗[S] B
  haveI : Nontrivial P := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain S A B
    (RingHom.lift_injective_of_ker_le_ideal I ha le_rfl) (RingHom.lift_injective_of_ker_le_ideal I hb h.ge)
  let L : A →ₐ[S] P := Algebra.TensorProduct.includeLeft
  let T : B →ₐ[S] P := Algebra.TensorProduct.includeRight
  obtain ⟨m, hm⟩ := Ideal.exists_maximal P
  haveI := hm
  letI := Ideal.Quotient.field m
  let q := Ideal.Quotient.mk m
  refine ⟨P ⧸ m, inferInstance, q.comp L.toRingHom, q.comp T.toRingHom, RingHom.ext fun x => ?_⟩
  have he := (L.commutes (Ideal.Quotient.mk I x)).trans (T.commutes (Ideal.Quotient.mk I x)).symm
  change L (u (Ideal.Quotient.mk I x)) = T (v (Ideal.Quotient.mk I x)) at he
  rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at he
  exact congrArg q he

end ZilberPink.OrbitDescent
