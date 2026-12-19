import ZilberPink.AZDerivation

/-!
# Tangents to bracket automorphisms

Differentiating the quadratic equations expressing
bracket preservation gives the derivation law.
-/

namespace ZilberPink.Arithmetic

open MvPolynomial

variable {K : Type*} [Field K] {r : ℕ} {S : Set (Square K r)} {A : Square K r}

theorem Tangent.quadratic {I : Type*} [Fintype I] (h : Tangent K S A) (l : Square K r →ₗ[K] K)
    (b c : I → Square K r →ₗ[K] K) (he : ∀ P ∈ S, l P = ∑ i, b i P * c i P) :
    l A = ∑ i, (b i A * c i 1 + b i 1 * c i A) := by
  obtain ⟨p, hp, hp'⟩ := exists_entry_linear l
  choose u hu hu' using fun i => exists_entry_linear (b i)
  choose v hv hv' using fun i => exists_entry_linear (c i)
  let q := ∑ i, u i * v i
  have hh : ∀ P ∈ S, eval (entries P) (p - q) = 0 := by
    intro P hP
    simp only [map_sub, q, map_sum, map_mul, hu, hv, hp, he P hP, sub_self]
  have hd := tangent_iff_entries.mp h _ hh
  have hs (z w) : diffTest (p - q) z w = diffTest p z w - diffTest q z w := by
    simp only [diffTest, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hs, sub_eq_zero, hp'] at hd
  simpa only [q, diffTest_sum, diffTest_mul, hu, hu', hv, hv'] using hd

end ZilberPink.Arithmetic

namespace ZilberPink.Coordinates.IntegralEmbedding

open Arithmetic

variable {r s : ℕ} (E : IntegralEmbedding (r*r) s) {K : Type*} [Field K]

private def applyVec (x : Fin s → K) : Square K s →ₗ[K] (Fin s → K) where
  toFun P := P.mulVec x
  map_add' _ _ := Matrix.add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

theorem bracket_tangent {S : Set (Square K s)} {A : Square K s}
    (hs : ∀ T ∈ S, ∀ x y, T.mulVec (E.br K x y) = E.br K (T.mulVec x) (T.mulVec y))
    (ha : Tangent K S A) (x y : Fin s → K) :
    A.mulVec (E.br K x y) = E.br K (A.mulVec x) y + E.br K x (A.mulVec y) := by
  funext i
  let l := (LinearMap.proj i).comp (applyVec (E.br K x y))
  let b := fun j => (Matrix.entryLinearMap K K i j).comp ((E.adjointMap K).comp (applyVec x))
  let c := fun j => (LinearMap.proj j).comp (applyVec y)
  have he : ∀ P ∈ S, l P = ∑ j, b j P * c j P := by
    intro P h
    change P.mulVec (E.br K x y) i = (E.adjointMap K (P.mulVec x)).mulVec (P.mulVec y) i
    rw [E.adjoint_mulVec, hs P h]
  have ht := ha.quadratic l b c he
  rw [Finset.sum_add_distrib] at ht
  change A.mulVec (E.br K x y) i = (E.adjointMap K (A.mulVec x)).mulVec ((1 : Square K s).mulVec y) i +
    (E.adjointMap K ((1 : Square K s).mulVec x)).mulVec (A.mulVec y) i at ht
  simpa only [Matrix.one_mulVec, E.adjoint_mulVec, Pi.add_apply] using ht

end ZilberPink.Coordinates.IntegralEmbedding
