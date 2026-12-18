import ZilberPink.Chow
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Cofactor parametrization of projective incidence

The column of the adjugate indexed by a distinguished row is
independent of that row. If the rows annihilate a given nonzero
vector, the column is proportional to the vector. With at least
two coordinates every multiple occurs, including zero.
-/

namespace ZilberPink.Chow

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def rows {R : Type} (h : Fin n × Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i l => h (i, l)

/-- The signed minors omitting row `j`, over the rationals. -/
noncomputable def crRat (j i : Fin n) : MvPolynomial (Fin n × Fin n) ℚ :=
  (rows MvPolynomial.X).adjugate i j

/-- The same minors as polynomials over the complex numbers. -/
noncomputable def cr (j i : Fin n) : MvPolynomial (Fin n × Fin n) ℂ :=
  MvPolynomial.map (algebraMap ℚ ℂ) (crRat j i)

theorem cr_algebraic (j i : Fin n) (d : Fin n × Fin n →₀ ℕ) :
    IsAlgebraic ℚ ((cr j i).coeff d) := by
  rw [cr, MvPolynomial.coeff_map]
  exact isAlgebraic_algebraMap _

private theorem eval_cr (j : Fin n) (h : Fin n × Fin n → ℂ) :
    (fun i => MvPolynomial.eval h (cr j i)) = (rows h).adjugate.col j := by
  let φ := (MvPolynomial.eval h).comp (MvPolynomial.map (algebraMap ℚ ℂ))
  have hm : φ.mapMatrix (rows MvPolynomial.X) = rows h := by
    ext i l
    simp [φ, rows]
  have he := φ.map_adjugate (rows MvPolynomial.X)
  rw [hm] at he
  exact congrArg (fun A : Mat n => A.col j) he

/-- Changing the distinguished row leaves every minor unchanged. -/
theorem eval_cr_congr (j : Fin n) {h h' : Fin n × Fin n → ℂ}
    (he : ∀ l ≠ j, ∀ t, h (l, t) = h' (l, t)) (i : Fin n) :
    MvPolynomial.eval h (cr j i) = MvPolynomial.eval h' (cr j i) := by
  rw [congrFun (eval_cr j h) i, congrFun (eval_cr j h') i]
  simp only [Matrix.col_apply, Matrix.adjugate_apply]
  congr 1
  ext l t
  by_cases hl : l = j
  · simp [hl]
  · simp [hl, rows, he l hl t]

private theorem pivot {v : Fin n → ℂ} (hv : v ≠ 0) : ∃ s, v s ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext h)

private theorem adjugate_proportional (j : Fin n) {v : Fin n → ℂ} (hv : v ≠ 0)
    (A : Mat n) (hA : A.mulVec v = 0) : ∃ c : ℂ, A.adjugate.col j = c • v := by
  obtain ⟨s, hs⟩ := pivot hv
  let D := A.updateRow j (Pi.single s (v s)⁻¹)
  have hD : D.mulVec v = Pi.single j 1 := by
    simp only [D, Matrix.updateRow_mulVec, hA, single_dotProduct, inv_mul_cancel₀ hs]
    rfl
  refine ⟨D.det, ?_⟩
  calc
    _ = D.adjugate.col j := by
      ext i
      simp only [Matrix.col_apply, Matrix.adjugate_apply, D, Matrix.updateRow_idem]
    _ = _ := by
      rw [← Matrix.mulVec_single_one, ← hD, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The cofactor vector lies in the specified line, even when the
matrix of hyperplanes has corank greater than one. -/
theorem cr_proportional (j : Fin n) {v : Fin n → ℂ} (hv : v ≠ 0) {h : Fin n × Fin n → ℂ}
    (hh : ∀ i, ∑ l, h (i, l) * v l = 0) :
    ∃ c : ℂ, (fun i => MvPolynomial.eval h (cr j i)) = c • v := by
  rw [eval_cr]
  exact adjugate_proportional j hv (rows h) (funext hh)

/-- Choose an independent system of annihilators outside row `j`. -/
private theorem exists_nonzero_adjugate (j : Fin n) {v : Fin n → ℂ} (hv : v ≠ 0) :
    ∃ A : Mat n, A.mulVec v = 0 ∧ A.adjugate.col j ≠ 0 := by
  obtain ⟨s, hs⟩ := pivot hv
  let σ := Equiv.swap j s
  let A : Mat n := fun i t =>
    (if σ i = t then 1 else 0) - (if t = s then v (σ i) / v s else 0)
  have ha (z : Fin n → ℂ) (i : Fin n) :
      A.mulVec z i = z (σ i) - v (σ i) / v s * z s := by
    simp [Matrix.mulVec, dotProduct, A, sub_mul, Finset.sum_sub_distrib, ite_mul]
  refine ⟨A, funext fun i => by simp [ha, hs], ?_⟩
  intro he
  have hd := congrFun he s
  rw [Matrix.col_apply, Matrix.adjugate_apply] at hd
  obtain ⟨z, hz, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [Matrix.updateRow_mulVec, single_one_dotProduct] at hzero
  have hzs : z s = 0 := by simpa using congrFun hzero j
  apply hz
  funext t
  obtain ⟨i, rfl⟩ := σ.surjective t
  by_cases hi : i = j
  · simpa [σ, hi] using hzs
  · simpa [hi, ha, hzs] using congrFun hzero i

private theorem adjugate_scale_row (A : Mat n) {l j : Fin n} (h : l ≠ j) (d : ℂ) :
    (A.updateRow l (d • A l)).adjugate.col j = d • A.adjugate.col j := by
  ext i
  simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rw [Matrix.updateRow_comm _ h, Matrix.det_updateRow_smul,
    Matrix.updateRow_comm _ h.symm, Matrix.updateRow_eq_self]

/-- Every multiple of the line representative occurs when the
number of coordinates is at least two. -/
theorem cr_surjective (hn : 2 ≤ n) (j : Fin n) {v : Fin n → ℂ} (hv : v ≠ 0) (c : ℂ) :
    ∃ h : Fin n × Fin n → ℂ, (∀ i, ∑ l, h (i, l) * v l = 0) ∧
      (fun i => MvPolynomial.eval h (cr j i)) = c • v := by
  obtain ⟨A, hA, ha⟩ := exists_nonzero_adjugate j hv
  obtain ⟨b, hb⟩ := adjugate_proportional j hv A hA
  have hb' : b ≠ 0 := by
    rintro rfl
    exact ha (hb.trans (zero_smul _ _))
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨l, hl⟩ := exists_ne j
  let B := A.updateRow l ((c / b) • A l)
  have hB : B.mulVec v = 0 := by
    have he : dotProduct (A l) v = 0 := congrFun hA l
    simp [B, Matrix.updateRow_mulVec, hA, smul_dotProduct, he]
  refine ⟨fun p => B p.1 p.2, fun i => congrFun hB i, ?_⟩
  rw [eval_cr]
  change B.adjugate.col j = c • v
  unfold B
  rw [adjugate_scale_row A hl, hb, smul_smul, div_mul_cancel₀ _ hb']

end ZilberPink.Chow
