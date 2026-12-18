import Mathlib.Algebra.MvPolynomial.Monad
import ZilberPink.Base
import ZilberPink.Chow

/-!
# Zariski closedness of projective incidence loci

In each chart every tuple of linear forms annihilating a projective
representative can be written as a tuple depending polynomially on
that representative. Testing all such tuples gives the zero set of
a family of polynomials invariant as a set under rescaling. The
test polynomial itself need not be homogeneous.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n i : ℕ} (M : ProjectiveModel X n)

/-- The fixed Chow presentation from the projective model. -/
def chow : Chow.Presentation X where
  n := n
  ambient := Set.univ
  rep := M.rep
  valid x _ := M.nonzero x
  inj x _ y _ := M.injective x y

/-- The tuple of linear forms through a representative, with free
coefficients indexed by the rows and columns. -/
noncomputable def test (j : Fin n) (b : Fin i × Fin n → ℂ) (v : Vec n)
    (p : Fin i × Fin n) : ℂ :=
  v j * b p - if p.2 = j then ∑ k, b (p.1, k) * v k else 0

theorem test_annihilates (j : Fin n) (b : Fin i × Fin n → ℂ) (v : Vec n) (l : Fin i) :
    ∑ k, test j b v (l, k) * v k = 0 := by
  simp only [test, sub_mul, ite_mul, zero_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [mul_comm]

private theorem test_smul (j : Fin n) (b : Fin i × Fin n → ℂ) (v : Vec n) (c : ℂ) :
    test j b (c • v) = test j (c • b) v := by
  funext p
  simp only [test, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm]

/-- Where the chart denominator is nonzero, dividing by it recovers
parameters for any tuple of forms through the point. -/
theorem exists_test {v : Vec n} (hv : v ≠ 0) (h : Fin i × Fin n → ℂ)
    (hh : ∀ l, ∑ k, h (l, k) * v k = 0) : ∃ j b, test j b v = h := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! he
    exact hv (funext he)
  refine ⟨j, (v j)⁻¹ • h, ?_⟩
  funext p
  simp [test, mul_assoc, ← Finset.mul_sum, hh, hj]

private noncomputable def linearTest (j : Fin n) (b : Fin i × Fin n → ℂ)
    (p : Fin i × Fin n) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.X j * MvPolynomial.C (b p) -
    if p.2 = j then ∑ k, MvPolynomial.C (b (p.1, k)) * MvPolynomial.X k else 0

private theorem eval_linearTest (j : Fin n) (b : Fin i × Fin n → ℂ) (v : Vec n)
    (p : Fin i × Fin n) : MvPolynomial.eval v (linearTest j b p) = test j b v p := by
  by_cases h : p.2 = j <;> simp [linearTest, test, h]

private theorem eval_test (j : Fin n) (b : Fin i × Fin n → ℂ) (v : Vec n)
    (f : MvPolynomial (Fin i × Fin n) ℂ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ (linearTest j b) f) =
      MvPolynomial.eval (test j b v) f := by
  calc
    _ = MvPolynomial.eval (fun p => MvPolynomial.eval v (linearTest j b p)) f :=
      MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) v (linearTest j b) f
    _ = _ := by simp only [eval_linearTest]

/-- The projective incidence test defines a Zariski closed set for
every polynomial, with no degree or coefficient restriction. -/
theorem isClosed_decode (i : ℕ) (f : MvPolynomial (Fin i × Fin n) ℂ) :
    IsClosed (Chow.decode M.chow i f) := by
  let C := {v : Vec n | ∀ j b, MvPolynomial.eval (test j b v) f = 0}
  let F := ⋃ j, Set.range (fun b => MvPolynomial.bind₁ (linearTest j b) f)
  apply (M.closed_iff _).mpr
  refine ⟨C, ⟨⟨F, ?_⟩, ?_⟩, ?_⟩
  · ext v
    constructor
    · intro hv g hg
      obtain ⟨j, b, rfl⟩ := Set.mem_iUnion.mp hg
      rw [eval_test]
      exact hv j b
    · intro hv j b
      rw [← eval_test]
      exact hv _ (Set.mem_iUnion.mpr ⟨j, b, rfl⟩)
  · intro v hv c _ j b
    rw [test_smul]
    exact hv j (c • b)
  · ext x
    constructor
    · intro hx j b
      exact hx.2 _ (test_annihilates j b (M.rep x))
    · intro hx
      refine ⟨Set.mem_univ _, fun h hh => ?_⟩
      obtain ⟨j, b, rfl⟩ := exists_test (M.nonzero x) h hh
      exact hx j b

/-- Every locus described in the model's own coordinates is closed. -/
theorem isClosed_of_described {Z : Set X} (hZ : Z ∈ Chow.described M.chow) : IsClosed Z := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hZ
  obtain ⟨i, _, f, _, rfl⟩ := Set.mem_iUnion₂.mp hk
  exact M.isClosed_decode i f

end ZilberPink.Coordinates.ProjectiveModel
