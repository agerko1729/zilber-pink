import ZilberPink.FlagOrbitDerivative
import ZilberPink.FlagRank
import ZilberPink.FrameClosure

/-!
# Rank equations for a moving filtration

For a fixed space of endomorphisms, project a spanning list to the
filtration-lowering entries in the moving frame. The adjugate clears
the determinant denominator. Minors of this polynomial matrix cut
out the locus of bounded filtered rank among invertible frames. The
equations are over the coefficient ring of the spanning list.
-/

namespace ZilberPink.Coordinates

variable {r n : ℕ} {R : Type*} [CommRing R]

private noncomputable def lowerMatrix (a : Fin r → ℤ) (T : Fin n → Mat r) (B : Mat r) :
    Matrix (lowerEntries a) (Fin n) ℂ :=
  fun ij t => lowerCoordinates a B (T t) ij

private theorem lowerMatrix_rank (a : Fin r → ℤ) (T : Fin n → Mat r) {B : Mat r}
    (hB : B.det ≠ 0) :
    Filtered.rank (parabolicSpace a B) (Submodule.span ℂ (Set.range T)) =
      ((lowerMatrix a T B).rank : ℤ) := by
  have he : (lowerMatrix a T B).col = lowerCoordinates a B ∘ T := rfl
  rw [rank_eq_finrank_lowerCoordinates a hB, Matrix.rank_eq_finrank_span_cols, he,
    Set.range_comp, Submodule.map_span]

private noncomputable def lowerPolynomials (a : Fin r → ℤ)
    (T : Fin n → Matrix (Fin r) (Fin r) R) :
    Matrix (lowerEntries a) (Fin n) (MvPolynomial (Fin r × Fin r) R) :=
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) R
  let C : R →+* MvPolynomial (Fin r × Fin r) R := MvPolynomial.C
  fun ij t => (X.adjugate * (T t).map C * X) ij.val.1 ij.val.2

private theorem eval_lowerPolynomials (a : Fin r → ℤ) (φ : R →+* ℂ)
    (T : Fin n → Matrix (Fin r) (Fin r) R) {B : Mat r} (hB : B.det ≠ 0) :
    (lowerPolynomials a T).map (MvPolynomial.eval₂ φ (fun ij => B ij.1 ij.2)) =
      B.det • lowerMatrix a (fun t => (T t).map φ) B := by
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) R
  let e := MvPolynomial.eval₂Hom φ (fun ij : Fin r × Fin r => B ij.1 ij.2)
  have hX : e.mapMatrix X = B := Matrix.mvPolynomialX_map_eval₂ φ B
  have hT (t : Fin n) : e.mapMatrix ((T t).map MvPolynomial.C) = (T t).map φ := by
    ext i j
    exact MvPolynomial.eval₂_C _ _ _
  have hA : B.adjugate = B.det • B⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hB, one_smul]
  ext ij t
  have he : e.mapMatrix (X.adjugate * (T t).map MvPolynomial.C * X) =
      B.det • (B⁻¹ * (T t).map φ * B) := by
    rw [map_mul, map_mul, e.map_adjugate, hX, hT, hA, Matrix.smul_mul, Matrix.smul_mul]
  exact congrArg (fun Y : Mat r => Y ij.val.1 ij.val.2) he

private theorem rank_le_iff_minors {I : Type*} [Fintype I] (A : Matrix I (Fin n) ℂ)
    (k : ℤ) :
    (A.rank : ℤ) ≤ k ↔ ∀ (s : Fin (k + 1).toNat → I) (t : Fin (k + 1).toNat → Fin n),
      (A.submatrix s t).det = 0 := by
  constructor
  · intro hk s t
    by_contra h
    have hle := Matrix.rank_submatrix_le A s t
    have he : (A.submatrix s t).rank = Fintype.card (Fin (k + 1).toNat) :=
      (Matrix.linearIndependent_rows_of_det_ne_zero h).rank_matrix
    rw [he, Fintype.card_fin] at hle
    omega
  · intro hz
    by_contra hk
    let p := (Fintype.equivFin I).symm
    let q := Equiv.refl (Fin n)
    have hle : (k + 1).toNat ≤ (A.submatrix p q).rank := by
      rw [A.rank_submatrix p q]
      omega
    obtain ⟨s, t, hne⟩ := (FlagRank.rank_iff_minor _ _).mp hle
    exact hne (hz (p ∘ s) t)

/-- A finite family over the same ring as the given spanning list.
For a negative bound the empty minor gives the equation one equals zero. -/
noncomputable def filteredRankEquations (a : Fin r → ℤ)
    (T : Fin n → Matrix (Fin r) (Fin r) R) (k : ℤ) :
    Finset (MvPolynomial (Fin r × Fin r) R) := by
  classical
  exact Finset.univ.image (fun st :
    (Fin (k + 1).toNat → lowerEntries a) × (Fin (k + 1).toNat → Fin n) =>
      ((lowerPolynomials a T).submatrix st.1 st.2).det)

/-- A rational spanning family in particular gives rational equations. -/
theorem filtered_rank_le_iff_equations (a : Fin r → ℤ) (φ : R →+* ℂ)
    (T : Fin n → Matrix (Fin r) (Fin r) R) {B : Mat r} (hB : B.det ≠ 0) (k : ℤ) :
    Filtered.rank (parabolicSpace a B) (Submodule.span ℂ (Set.range fun t => (T t).map φ)) ≤ k ↔
      ∀ p ∈ filteredRankEquations a T k,
        MvPolynomial.eval₂ φ (fun ij => B ij.1 ij.2) p = 0 := by
  classical
  let e := MvPolynomial.eval₂Hom φ (fun ij : Fin r × Fin r => B ij.1 ij.2)
  let A := lowerMatrix a (fun t => (T t).map φ) B
  have he (s : Fin (k + 1).toNat → lowerEntries a) (t : Fin (k + 1).toNat → Fin n) :
      e (((lowerPolynomials a T).submatrix s t).det) = 0 ↔ (A.submatrix s t).det = 0 := by
    have hm : e.mapMatrix ((lowerPolynomials a T).submatrix s t) =
        B.det • A.submatrix s t :=
      congrArg (fun M : Matrix (lowerEntries a) (Fin n) ℂ => M.submatrix s t)
        (eval_lowerPolynomials a φ T hB)
    rw [e.map_det, hm, Matrix.det_smul, mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ hB)
  rw [lowerMatrix_rank a _ hB, rank_le_iff_minors]
  constructor
  · intro hz p hp
    obtain ⟨⟨s, t⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact (he s t).mpr (hz s t)
  · intro hz s t
    exact (he s t).mp (hz _ (Finset.mem_image.mpr ⟨(s, t), Finset.mem_univ _, rfl⟩))

/-- The rank bound on an arbitrary fixed complex subspace is given
by finitely many polynomial equations in the entries of the frame. -/
theorem exists_filtered_rank_equations (a : Fin r → ℤ) (U : Submodule ℂ (Mat r)) (k : ℤ) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℂ), ∀ B : Mat r, B.det ≠ 0 →
      (Filtered.rank (parabolicSpace a B) U ≤ k ↔
        ∀ p ∈ E, MvPolynomial.eval (fun ij => B ij.1 ij.2) p = 0) := by
  obtain ⟨T, _, he, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (U : Set (Mat r))
  have hT := he.trans (Submodule.span_eq U)
  refine ⟨filteredRankEquations a T k, fun B hB => ?_⟩
  have hh := filtered_rank_le_iff_equations a (RingHom.id ℂ) T hB k
  change Filtered.rank (parabolicSpace a B) (Submodule.span ℂ (Set.range T)) ≤ k ↔ _ at hh
  rwa [hT] at hh

/-- Upper bounds on the orbit rank persist on the relative Zariski
closure in the space of frames. The fixed subspace can be arbitrary. -/
theorem filtered_rank_le_on_closure (a : Fin r → ℤ) (U : Submodule ℂ (Mat r))
    {S : Set (Mat r)} {k : ℤ} {B : Mat r} (hS : ∀ C ∈ S, C.det ≠ 0)
    (hr : ∀ C ∈ S, Filtered.rank (parabolicSpace a C) U ≤ k) (hB : B ∈ frameClosure S) :
    Filtered.rank (parabolicSpace a B) U ≤ k := by
  obtain ⟨E, hE⟩ := exists_filtered_rank_equations a U k
  exact (hE B hB.1).mpr fun p hp =>
    hB.2 p (fun C hC => (hE C (hS C hC)).mp (hr C hC) p hp)

end ZilberPink.Coordinates
