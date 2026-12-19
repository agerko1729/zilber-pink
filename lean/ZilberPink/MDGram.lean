import ZilberPink.MDSubspace
import ZilberPink.MDIntegers
import ZilberPink.IntegralGeneric

/-!
# Determinants on invariant complex subspaces

On a Weil-stable subspace the sesquilinear form induced by the
polarization is nondegenerate. Real isometries preserving the
subspace therefore act with determinant of absolute value one.
Field automorphisms preserve the family of invariant subspaces.
-/

namespace ZilberPink.Coordinates.ComplexEmbedding

open Set
open scoped ComplexOrder

variable {r s : ℕ} (E : ComplexEmbedding r s) {G : Set (Mat r)}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem gram_unit (hB : Polarized w a Q B)
    (h : E.Preserves (torusOperator w a B Complex.I)) :
    IsUnit (E.A.conjTranspose * (Q.map (algebraMap ℚ ℂ)).transpose * E.A).det := by
  have hp := (weil_posDef hB).conjTranspose_mul_mul_same E.leftInverse.injective
  have hh : E.A.conjTranspose * ((Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I) * E.A =
      (E.A.conjTranspose * (Q.map (algebraMap ℚ ℂ)).transpose * E.A) * E.l (torusOperator w a B Complex.I) := by
    simp only [Matrix.mul_assoc]
    rw [h]
  rw [hh] at hp
  have hu := ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit).ne_zero
  rw [Matrix.det_mul] at hu
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hu)

theorem norm_det_eq_one (hB : Polarized w a Q B)
    (h : E.Preserves (torusOperator w a B Complex.I)) (e : RationalChange r)
    (he : E.Preserves e.l) (hi : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    ‖(E.l e.l).det‖ = 1 := by
  let P := (Q.map (algebraMap ℚ ℂ)).transpose
  let H := E.A.conjTranspose * P * E.A
  have hn : H.det ≠ 0 := (E.gram_unit hB h).ne_zero
  have ht : e.l.conjTranspose = e.l.transpose := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat j i
    simp [← hq]
  have hi' : e.l.conjTranspose * P * e.l = P := by
    simpa only [ht, P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose ((pairing_isometry_iff _ _ _).mp hi)
  have hd : (E.l e.l).conjTranspose * H * E.l e.l = H := by
    calc
      _ = (E.A * E.l e.l).conjTranspose * P * (E.A * E.l e.l) := by
        simp only [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = E.A.conjTranspose * (e.l.conjTranspose * P * e.l) * E.A := by
        rw [← he]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hi']
  have hh := congrArg Matrix.det hd
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_right_comm] at hh
  have hh' : star (E.l e.l).det * (E.l e.l).det = 1 :=
    mul_right_cancel₀ hn (hh.trans (one_mul _).symm)
  have hh'' := congrArg norm hh'
  rw [norm_mul, norm_star, norm_one] at hh''
  nlinarith only [hh'', norm_nonneg (E.l e.l).det]

theorem exists_det_polynomial : ∃ p : MvPolynomial (Fin r × Fin r) ℂ,
    ∀ T : Mat r, MvPolynomial.eval (fun ij => T ij.1 ij.2) p = (E.l T).det := by
  let D : Matrix (Fin s) (Fin s) (MvPolynomial (Fin r × Fin r) ℂ) :=
    fun i j => ∑ k, (∑ l, MvPolynomial.C (E.L i l) * MvPolynomial.X (l, k)) * MvPolynomial.C (E.A k j)
  refine ⟨D.det, fun T => ?_⟩
  let e := MvPolynomial.eval (fun ij : Fin r × Fin r => T ij.1 ij.2)
  have hm : D.map e = E.l T := by
    ext i j
    change e (D i j) = _
    simp [e, D, l_apply, Matrix.mul_apply]
  exact (e.map_det D).trans (congrArg Matrix.det hm)

theorem finite_det (hG : RationalGroup G) (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)
    (hE : ∀ T ∈ G, E.Preserves T) (Γ : Subgroup (RationalChange r))
    (hΓ : Γ ≤ hG.integralPoints)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    (range fun e : Γ => (E.l e.val.l).det).Finite := by
  obtain ⟨p, hp⟩ := E.exists_det_polynomial
  have hi (e : Γ) (t : Fin r × Fin r) : ∃ n : ℤ, (n : ℂ) = e.val.l t.1 t.2 :=
    (hΓ e.property).1.1 t.1 t.2
  simp_rw [← hp]
  apply FixedSpan.finite_eval_of_bounded_conjugates p _ hi
  intro σ
  refine ⟨1, fun e => ?_⟩
  have he : e.val.l.map σ = e.val.l := by
    ext i j
    obtain ⟨q, hq⟩ := e.val.l_rat i j
    change σ (e.val.l i j) = e.val.l i j
    rw [← hq, map_ratCast]
  have hm := E.map_l σ e.val.l
  rw [he] at hm
  rw [hp, σ.map_det]
  change ‖((E.l e.val.l).map σ).det‖ ≤ 1
  rw [← hm]
  exact ((E.map σ).norm_det_eq_one hB
    (E.map_preserves σ hG hE (hT (torusOperator_mem w a B hB.basis Complex.I_ne_zero)))
    e.val (E.map_preserves σ hG hE (hΓ e.property).2) (hQ _ e.property)).le

end ZilberPink.Coordinates.ComplexEmbedding
