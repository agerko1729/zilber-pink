import Mathlib.Algebra.MvPolynomial.Funext
import ZilberPink.DefinedOverAlgebraics
import ZilberPink.ProjectiveChow

/-!
# Finite homogeneous equations from projective incidence

Write the tuple of hyperplanes through a point in terms of free
parameters. Each entry is bilinear in the parameters and the point
coordinates. After substitution, the coefficient of each parameter
monomial is homogeneous in the point coordinates of the same degree.
Over the infinite field of complex numbers the test vanishes for
all parameter values exactly when all those coefficients vanish.
Only finitely many monomials occur.
-/

namespace ZilberPink.Chow

open MvPolynomial Coordinates
open Coordinates.ProjectiveModel (test test_annihilates exists_test)

private noncomputable abbrev K := algebraicClosure ℚ ℂ

private noncomputable def inc : K →+* ℂ := algebraMap K ℂ

variable {I J : Type}

/-- Polynomials in parameters whose coefficients are homogeneous in
the coordinates of degree equal to the parameter monomial degree. -/
private noncomputable def matching (I J : Type) : Subring (MvPolynomial J (MvPolynomial I K)) where
  carrier := {g | ∀ e, (g.coeff e).IsHomogeneous e.degree}
  zero_mem' := by intro e; rw [coeff_zero]; exact isHomogeneous_zero _ _ _
  one_mem' := by
    classical
    intro e
    rw [coeff_one]
    by_cases h : 0 = e
    · subst e; simp [isHomogeneous_one]
    · rw [if_neg h]; exact isHomogeneous_zero _ _ _
  add_mem' := by
    intro f g hf hg e
    rw [coeff_add]
    exact (hf e).add (hg e)
  neg_mem' := by
    intro g hg e
    rw [coeff_neg]
    exact (homogeneousSubmodule I K e.degree).neg_mem (hg e)
  mul_mem' := by
    classical
    intro f g hf hg e
    rw [coeff_mul]
    apply IsHomogeneous.sum
    intro a ha
    rw [← Finset.mem_antidiagonal.mp ha, map_add]
    exact (hf a.1).mul (hg a.2)

private theorem matching_C (c : K) : C (C c) ∈ matching I J := by
  classical
  intro e
  rw [coeff_C]
  by_cases h : 0 = e
  · subst e; simp [isHomogeneous_C]
  · rw [if_neg h]; exact isHomogeneous_zero _ _ _

private theorem matching_pair (i : I) (j : J) : C (X i) * X j ∈ matching I J := by
  classical
  intro e
  rw [coeff_C_mul, coeff_X']
  by_cases h : Finsupp.single j 1 = e
  · subst e; simp [isHomogeneous_X]
  · rw [if_neg h, mul_zero]; exact isHomogeneous_zero _ _ _

variable {n i : ℕ}

private noncomputable def universal (j : Fin n) (p : Fin i × Fin n) :
    MvPolynomial (Fin i × Fin n) (MvPolynomial (Fin n) K) :=
  C (X j) * X p - if p.2 = j then ∑ k, C (X k) * X (p.1, k) else 0

private theorem universal_mem (j : Fin n) (p : Fin i × Fin n) :
    universal j p ∈ matching (Fin n) (Fin i × Fin n) := by
  unfold universal
  apply Subring.sub_mem _ (matching_pair j p)
  split
  · let g : Fin n → MvPolynomial (Fin i × Fin n) (MvPolynomial (Fin n) K) :=
      fun k => C (X k) * X (p.1, k)
    have hg (k : Fin n) : g k ∈ matching (Fin n) (Fin i × Fin n) := matching_pair k (p.1, k)
    exact Subring.sum_mem (matching (Fin n) (Fin i × Fin n)) (t := Finset.univ) (f := g)
      (fun k _ => hg k)
  · exact Subring.zero_mem _

private noncomputable def substitute (j : Fin n) (f : MvPolynomial (Fin i × Fin n) K) :
    MvPolynomial (Fin i × Fin n) (MvPolynomial (Fin n) K) :=
  eval₂ (C.comp C) (universal j) f

private theorem substitute_mem (j : Fin n) (f : MvPolynomial (Fin i × Fin n) K) :
    substitute j f ∈ matching (Fin n) (Fin i × Fin n) := by
  unfold substitute
  induction f using MvPolynomial.induction_on with
  | C c => rw [eval₂_C]; exact matching_C c
  | add f g hf hg => rw [eval₂_add]; exact Subring.add_mem _ hf hg
  | mul_X f p hf => rw [eval₂_mul, eval₂_X]; exact Subring.mul_mem _ hf (universal_mem j p)

private theorem eval_substitute (j : Fin n) (f : MvPolynomial (Fin i × Fin n) K)
    (v : Vec n) (b : Fin i × Fin n → ℂ) :
    eval b (MvPolynomial.map (eval₂Hom inc v) (substitute j f)) =
      eval (test j b v) (MvPolynomial.map inc f) := by
  let q := eval₂Hom (eval₂Hom inc v) b
  have hc : q.comp (C.comp C) = inc := by
    ext c
    simp [q]
  have hu (p : Fin i × Fin n) : q (universal j p) = test j b v p := by
    by_cases h : p.2 = j <;> simp [q, universal, test, h, mul_comm]
  rw [eval_map, eval_map]
  change q (eval₂ (C.comp C) (universal j) f) = _
  rw [eval₂_comp_left, hc]
  simp only [Function.comp_def, hu]

private theorem test_iff_coeff (j : Fin n) (f : MvPolynomial (Fin i × Fin n) K) (v : Vec n) :
    (∀ b, eval (test j b v) (MvPolynomial.map inc f) = 0) ↔
      ∀ e ∈ (substitute j f).support, eval v (MvPolynomial.map inc ((substitute j f).coeff e)) = 0 := by
  let g := MvPolynomial.map (eval₂Hom inc v) (substitute j f)
  have he (e) : g.coeff e = eval v (MvPolynomial.map inc ((substitute j f).coeff e)) := by
    simp only [g, coeff_map, eval_map]
    rfl
  constructor
  · intro h e _
    have hg : g = 0 := MvPolynomial.funext fun b => by
      rw [map_zero]
      exact (eval_substitute j f v b).trans (h b)
    rw [← he, hg, coeff_zero]
  · intro h b
    have hg : g = 0 := by
      ext e
      rw [he, coeff_zero]
      by_cases h' : e ∈ (substitute j f).support
      · exact h e h'
      · rw [notMem_support_iff.mp h', map_zero, map_zero]
    rw [← eval_substitute, show MvPolynomial.map (eval₂Hom inc v) (substitute j f) = 0 from hg,
      map_zero]

variable {P : Type} (T : Presentation P)

/-- For any incidence polynomial with algebraic coefficients, the
decoded locus has finite homogeneous equations over the same field. -/
theorem definedOverAlgebraics_decode {f : MvPolynomial (Fin i × Fin T.n) ℂ}
    (hf : ∀ e, IsAlgebraic ℚ (f.coeff e)) : DefinedOverAlgebraics T (decode T i f) := by
  classical
  obtain ⟨g, hg⟩ := exists_algebraic_lift hf
  change MvPolynomial.map inc g = f at hg
  let p := fun j e => MvPolynomial.map inc ((substitute j g).coeff e)
  let F := Finset.univ.biUnion (fun j => (substitute j g).support.image (p j))
  have hF (j : Fin T.n) (e) (he : e ∈ (substitute j g).support) : p j e ∈ F :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
  refine ⟨F, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨⟨e.degree, (substitute_mem j g e).map inc⟩, algebraic_map _⟩
  · ext x
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun q hq => ?_⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
      apply (test_iff_coeff j g (T.rep x)).mp _ e he
      rw [hg]
      exact fun b => h _ (test_annihilates j b (T.rep x))
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun u hu => ?_⟩
      obtain ⟨j, b, rfl⟩ := exists_test (T.valid x hx) u hu
      rw [← hg]
      exact (test_iff_coeff j g (T.rep x)).mpr (fun e he => h _ (hF j e he)) b

/-- Describability implies definability over the algebraic numbers
in the fixed projective coordinates. -/
theorem definedOverAlgebraics_of_described {Z : Set P} (hZ : Z ∈ described T) :
    DefinedOverAlgebraics T Z := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hZ
  obtain ⟨i, _, f, hf, rfl⟩ := Set.mem_iUnion₂.mp hk
  exact definedOverAlgebraics_decode T ((HeightBox.exists_forms_iff f).mp ⟨k, hf⟩)

end ZilberPink.Chow
