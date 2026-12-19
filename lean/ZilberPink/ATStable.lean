import ZilberPink.ATEntries

/-!
# Stability under an invariant derivation

A tangent matrix at the identity gives a left-invariant
vector field. It preserves the polynomial equations of
any multiplicatively closed set of matrices.
-/

namespace ZilberPink.Arithmetic

open MvPolynomial

variable {K : Type*} [Field K] {r : ℕ}

private def mulRight (A : Square K r) : Square K r →ₗ[K] Square K r where
  toFun X := X * A
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _

private def mulLeft (A : Square K r) : Square K r →ₗ[K] Square K r where
  toFun X := A * X
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

theorem exists_derivative_test (X : Square K r) (p : MvPolynomial (Fin (r * r)) K) :
    ∃ q : MvPolynomial (Fin (r * r)) K,
      ∀ A : Square K r, eval (entries A) q = diffTest p (entries A) (entries (A * X)) := by
  choose f hf _ using fun i => exists_entry_linear ((entry i).comp (mulRight X))
  refine ⟨∑ i, pderiv i p * f i, fun A => ?_⟩
  simp only [map_sum, map_mul, hf]
  rfl

theorem Tangent.translated {S : Set (Square K r)} {X A : Square K r} (hx : Tangent K S X)
    (h : ∀ B ∈ S, A * B ∈ S) {p : MvPolynomial (Fin (r * r)) K} (hp : ∀ B ∈ S, eval (entries B) p = 0) :
    diffTest p (entries A) (entries (A * X)) = 0 := by
  let v := fun i => (entry i).comp (mulLeft A)
  have hv : Vanishes S v p := by
    intro B hb
    change eval (entries (A * B)) p = 0
    exact hp (A * B) (h B hb)
  have he := hx _ v p hv
  change diffTest p (entries (A * 1)) (entries (A * X)) = 0 at he
  rwa [mul_one] at he

end ZilberPink.Arithmetic
