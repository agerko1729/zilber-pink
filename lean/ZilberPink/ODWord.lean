import ZilberPink.OWPower
import ZilberPink.ODImages
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A polynomial parametrization of a tensor orbit

Maps are evaluated on all matrices. The principal open set
of nonzero determinant will select changes of basis.
-/

namespace ZilberPink.OrbitDescent

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [DecidableEq ι] in
theorem power_mul (A B : Matrix ι ι ℂ) : power α (A * B) = power α A * power α B := by
  ext i j
  simp only [power, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

omit [Fintype ι] [DecidableEq α] in
theorem power_one : power α (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  simp only [power, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  rw [if_neg h]
  obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
    by_contra! he
    exact h (funext he)
  exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

abbrev Copies (ι α β : Type) := β → (α → ι) → ℂ

noncomputable def act (A : Matrix ι ι ℂ) : Copies ι α β →ₗ[ℂ] Copies ι α β :=
  LinearMap.pi fun j => (power α A).mulVecLin.comp (LinearMap.proj j)

omit [DecidableEq ι] in
theorem act_mul (A B : Matrix ι ι ℂ) (x : Copies ι α β) :
    act (A * B) x = act A (act B x) := by
  funext j
  change (power α (A * B)).mulVec (x j) = (power α A).mulVec ((power α B).mulVec (x j))
  rw [power_mul, Matrix.mulVec_mulVec]

theorem act_one (x : Copies ι α β) : act (1 : Matrix ι ι ℂ) x = x := by
  funext j
  exact (congrArg (fun T => T.mulVec (x j)) power_one).trans (Matrix.one_mulVec _)

noncomputable def parameter (ι : Type) : Matrix ι ι (MvPolynomial (ι × ι) ℂ) :=
  fun j k => MvPolynomial.X (j, k)

theorem eval_det (u : ι × ι → ℂ) :
    MvPolynomial.eval u (parameter ι).det = Matrix.det (fun j k => u (j, k)) := by
  rw [RingHom.map_det]
  congr 1
  ext j k
  simp [parameter]

noncomputable def orbitPoly (x : Copies ι α β) (i : β × (α → ι)) : MvPolynomial (ι × ι) ℂ :=
  ∑ j, power α (parameter ι) i.2 j * MvPolynomial.C (x i.1 j)

omit [DecidableEq ι] in
theorem values_orbitPoly (x : Copies ι α β) (u : ι × ι → ℂ) :
    values (orbitPoly x) u = Function.uncurry (act (Matrix.of fun j k => u (j, k)) x) := by
  ext i
  change _ = (power α (Matrix.of fun j k => u (j, k))).mulVec (x i.1) i.2
  simp [values, orbitPoly, power, parameter, Matrix.mulVec, dotProduct]

end ZilberPink.OrbitDescent
