import ZilberPink.ChowAudit
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The effect of allowing arbitrary projective coordinates

The incidence test describes each coordinate hyperplane using a
determinant with rational coefficients. A presentation chosen after
a finite family of subsets is specified can therefore encode the
entire family by indicators. This observation concerns the freedom
in the choice of coordinates. It supplies no height estimates or
algebraic embedding of the ambient space.
-/

namespace ZilberPink.Chow

open Set

variable {P : Type} {n : ℕ}

/-- Replace column `j` by the corresponding column of the identity matrix. -/
private def replaceColumn {R : Type} [Zero R] [One R] (j : Fin n)
    (h : Fin n × Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i t => if t = j then (if i = j then 1 else 0) else h (i, t)

private theorem eval_replaceColumn (j : Fin n) (h : Fin n × Fin n → ℂ) :
    MvPolynomial.eval h (MvPolynomial.map (algebraMap ℚ ℂ)
      (replaceColumn j MvPolynomial.X).det) = (replaceColumn j h).det := by
  let φ := (MvPolynomial.eval h).comp (MvPolynomial.map (algebraMap ℚ ℂ))
  change φ _ = _
  rw [φ.map_det]
  congr 1
  ext i t
  by_cases ht : t = j
  · by_cases hi : i = j <;> simp [replaceColumn, ht, hi]
  · simp [replaceColumn, ht, φ]

/-- A coordinate hyperplane is recovered by testing all tuples of hyperplanes
through the given point. Only the minor deleting row and column `j` is needed. -/
theorem coordinate_zero_described (T : Presentation P) (j : Fin T.n) :
    {x ∈ T.ambient | T.rep x j = 0} ∈ described T := by
  let p := MvPolynomial.map (algebraMap ℚ ℂ) (replaceColumn j MvPolynomial.X).det
  obtain ⟨k, hk⟩ := (HeightBox.exists_forms_iff p).mpr (by
    intro d
    simp only [p, MvPolynomial.coeff_map]
    exact isAlgebraic_algebraMap _)
  refine mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨T.n, ⟨by have := j.isLt; omega, le_rfl⟩, p, hk, ?_⟩⟩
  ext x
  constructor
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    by_contra hj
    let h := fun s : Fin T.n × Fin T.n =>
      (if s.1 = s.2 then 1 else 0) - (if s.2 = j then T.rep x s.1 / T.rep x j else 0)
    have hz (i : Fin T.n) : ∑ t, h (i, t) * T.rep x t = 0 := by
      simp [h, sub_mul, Finset.sum_sub_distrib, ite_mul, hj]
    have hI : replaceColumn j h = 1 := by
      ext i t
      by_cases ht : t = j <;> simp [replaceColumn, h, ht, Matrix.one_apply]
    have he' := he h hz
    simp only [p, eval_replaceColumn, hI, Matrix.det_one] at he'
    exact one_ne_zero he'
  · rintro ⟨hx, hj⟩
    refine ⟨hx, fun h he => ?_⟩
    simp only [p, eval_replaceColumn]
    by_contra hd
    apply T.valid x hx
    apply Matrix.eq_zero_of_mulVec_eq_zero hd
    funext i
    change ∑ t, replaceColumn j h i t * T.rep x t = 0
    rw [← he i]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = j <;> simp [replaceColumn, ht, hj]

/-- For a type admitting an injection into the complex numbers, any finite
family of subsets can be described by a single freely chosen presentation.
No geometric property of the subsets is needed. -/
theorem exists_presentation_of_injective (f : P → ℂ) (hf : Function.Injective f)
    (C : Finset (Set P)) : ∃ T : Presentation P, T.ambient = univ ∧ ↑C ⊆ described T := by
  classical
  let I := Option (Option ↥C)
  let e := Fintype.equivFin I
  let v (x : P) : I → ℂ
    | none => 1
    | some none => f x
    | some (some Z) => if x ∈ Z.val then 0 else 1
  let T : Presentation P := {
    n := Fintype.card I
    ambient := univ
    rep := fun x j => v x (e.symm j)
    valid := by
      intro x _ h
      have h1 := congrFun h (e none)
      simp [v] at h1
    inj := by
      intro x _ y _ c _ h
      have h1 := congrFun h (e none)
      have hc : 1 = c := by simpa [v] using h1
      have h2 := congrFun h (e (some none))
      apply hf
      simpa [v, ← hc] using h2
  }
  refine ⟨T, rfl, fun Z hZ => ?_⟩
  let j := e (some (some ⟨Z, hZ⟩))
  have he : {x ∈ T.ambient | T.rep x j = 0} = Z := by
    ext x
    simp [T, j, v]
  exact he ▸ coordinate_zero_described T j

/-- If both the presentation and the costs are existentially quantified,
the abstract estimates amount to finiteness of the optima. In the reverse
direction the coordinates depend on all the optima, so this equivalence
does not give an independent argument for their finiteness. -/
theorem exists_free_estimates_iff (f : P → ℂ) (hf : Function.Injective f)
    {a d : Set P → ℤ} {U : Set (Set P)}
    (ha : ∀ Z ∈ U, 0 ≤ a Z) (hd : ∀ Z ∈ U, 0 ≤ d Z) :
    (∃ (T : Presentation P) (B H : Set P → ℕ), Estimates T a d U B H) ↔
      (optima (fun Y => a Y - d Y) U).Finite := by
  classical
  constructor
  · rintro ⟨T, B, H, h⟩
    exact h.comparison.finite
  · intro h
    obtain ⟨T, hT, hC⟩ := exists_presentation_of_injective f hf h.toFinset
    rw [h.coe_toFinset] at hC
    refine ⟨T, (exists_estimates_iff ha hd ?_).mpr ⟨h, hC⟩⟩
    rw [hT]
    exact fun Z _ => subset_univ Z

end ZilberPink.Chow
