import ZilberPink.Twist
import ZilberPink.FilteredDetector
import ZilberPink.HodgeMetric

/-!
# Polarization on the twisted tensor space

On the retained degrees the torus element `-1` acts trivially.
This makes the induced pairing symmetric. Conjugation negates the
twisted Hodge index and the Gram matrix pairs only opposite indices.
The positive definite Weil form restricts to the retained degrees.
-/

namespace ZilberPink.Coordinates.Twist

open Tensor
open scoped ComplexOrder

variable {r : ℕ} (m k : ℕ) {w : ℤ} {a : Fin r → ℤ}
  {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

/-- Each selected column has circle weight twice its twisted index. -/
theorem rep_circle_columns (hB : B.det ≠ 0) (a : Fin r → ℤ)
    {t : ℂ} (ht : t ≠ 0) (hs : star t = t⁻¹) (i j : Fin (size r m k w)) :
    (rep m k w (torusOperator w a B t) * rep m k w B) i j =
      rep m k w B i j * t ^ (2 * tag m k w a j) := by
  have he : rho m k (torusOperator w a B t * B) =
      rho m k B * Matrix.diagonal (fun s => t ^ weight w a s) := by
    rw [rho_mul, rho_torusOperator _ _ _ _ _ ht hs, mul_assoc, ← rho_mul,
      B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), rho_one, mul_one]
  rw [← rep_mul, tag_eq]
  simp only [rep, Matrix.submatrix_apply, he, Matrix.mul_diagonal]

theorem rep_circle_piece (hB : B.det ≠ 0) {t : ℂ} (ht : t ≠ 0) (hs : star t = t⁻¹)
    {p : ℤ} {v : Vec (size r m k w)} (hv : v ∈ piece (tag m k w a) (rep m k w B) p) :
    (rep m k w (torusOperator w a B t)).mulVec v = t ^ (2 * p) • v :=
  (column_action_iff _ _ _ (fun p => t ^ (2 * p))).mp
    (rep_circle_columns m k hB a ht hs) p v hv

private theorem rep_sign (hB : B.det ≠ 0) (a : Fin r → ℤ) :
    rep m k w ((-1 : ℂ) ^ w • (1 : Mat r)) = 1 := by
  have ht : torusOperator w a B (-1) = (-1 : ℂ) ^ w • (1 : Mat r) := by
    simpa using torusOperator_real w a B hB (-1) (by simp)
  have he : rep m k w (torusOperator w a B (-1)) * rep m k w B = rep m k w B := by
    ext i j
    rw [rep_circle_columns m k hB a (by simp) (by simp), zpow_mul, zpow_two]
    simp
  have hh := congrArg (· * (rep m k w B)⁻¹) he
  dsimp only at hh
  rwa [ht, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (rep_det m k w hB)),
    mul_one] at hh

private theorem rep_symmetric (hB : Polarized w a Q B) :
    rep m k w (Q.map (algebraMap ℚ ℂ)) = (rep m k w (Q.map (algebraMap ℚ ℂ))).transpose := by
  let A := Q.map (algebraMap ℚ ℂ)
  have he : A = ((-1 : ℂ) ^ w • (1 : Mat r)) * A.transpose := by
    rw [smul_mul_assoc, one_mul]
    ext i j
    change (Q i j : ℂ) = (-1 : ℂ) ^ w * (Q j i : ℂ)
    rw [hB.parity i j]
    push_cast
    rfl
  change rep m k w A = (rep m k w A).transpose
  nth_rw 1 [he]
  rw [rep_mul, rep_sign m k hB.basis a, one_mul, rep_transpose]

private theorem rep_realForm (hB : Polarized w a Q B) (p : ℤ) {v : Vec (size r m k w)}
    (hv : v ∈ piece (tag m k w a) (rep m k w B) p) :
    star v ∈ piece (tag m k w a) (rep m k w B) (0 - p) := by
  obtain ⟨u, hu, rfl⟩ := hv
  let T := B⁻¹ * B.map (starRingEnd ℂ)
  refine ⟨(rep m k w T).mulVec (star u), ?_, ?_⟩
  · intro i hi
    change tag m k w a i ≠ 0 - p at hi
    change (∑ j, rep m k w T i j * star (u j)) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : rep m k w T i j = 0
    · rw [h, zero_mul]
    · have he : weight w a (idx r m k w i) = -weight w a (idx r m k w j) :=
        rho_conj_weight hB h
      rw [← tag_eq, ← tag_eq] at he
      rw [hu j (by omega : tag m k w a j ≠ p), star_zero, mul_zero]
  · have he : B * T = B.map (starRingEnd ℂ) := by
      unfold T
      rw [← mul_assoc, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis), one_mul]
    rw [Matrix.mulVec_mulVec, ← rep_mul, he, rep_conj]
    exact funext fun i => ((starRingEnd ℂ).map_mulVec (rep m k w B) u i).symm

private theorem rep_opposite {A : Mat r} (hA : ∀ i j, A i j ≠ 0 → a i + a j = w)
    {i j : Fin (size r m k w)} (h : rep m k w A i j ≠ 0) :
    tag m k w a i + tag m k w a j = 0 := by
  let s := idx r m k w i
  let t := idx r m k w j
  have he : weight w a s = -weight w a t := by
    simp only [weight, label, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have hb : Stack.block (act m A) (s l) (t l) ≠ 0 :=
      fun hz => h (Finset.prod_eq_zero hl hz)
    have hm : act m A (s l).1 (t l).1 ≠ 0 :=
      fun hz => hb (by simp [Stack.block, hz])
    apply Finset.sum_congr rfl
    intro n hn
    have hp : pad A ((s l).1 n) ((t l).1 n) ≠ 0 :=
      fun hz => hm (Finset.prod_eq_zero hn hz)
    generalize (s l).1 n = x at hp ⊢
    generalize (t l).1 n = y at hp ⊢
    rcases x with _ | x <;> rcases y with _ | y
    · simp
    · exact (hp rfl).elim
    · exact (hp rfl).elim
    · have := hA x y hp
      change 2 * a x - w = -(2 * a y - w)
      omega
  unfold s t at he
  rw [← tag_eq, ← tag_eq] at he
  omega

variable {P : Matrix (Fin (size r m k w)) (Fin (size r m k w)) ℚ}

private theorem rep_orthogonal (hB : Polarized w a Q B)
    (hP : P.map (algebraMap ℚ ℂ) = rep m k w (Q.map (algebraMap ℚ ℂ)))
    {p q : ℤ} {v u : Vec (size r m k w)} (hv : v ∈ piece (tag m k w a) (rep m k w B) p)
    (hu : u ∈ piece (tag m k w a) (rep m k w B) q) (hpq : p + q ≠ 0) :
    pairing P v u = 0 := by
  let A := B.transpose * Q.map (algebraMap ℚ ℂ) * B
  have hA (i j : Fin r) (hij : A i j ≠ 0) : a i + a j = w := by
    by_contra h
    have hh := hB.orthogonal _ _ _ _ (column_in_piece a B i) (column_in_piece a B j) h
    rw [pairing_eq_dotProduct] at hh
    apply hij
    unfold A
    rw [mul_assoc]
    exact hh
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, rfl⟩ := hu
  rw [pairing_eq_dotProduct, hP, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← rep_transpose, ← rep_mul, ← rep_mul]
  change ∑ i, x i * (∑ j, rep m k w A i j * y j) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : tag m k w a i = p
  · rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : rep m k w A i j = 0
    · rw [hij, zero_mul, mul_zero]
    · have he := rep_opposite m k hA hij
      rw [hy j (by omega : tag m k w a j ≠ q), mul_zero, mul_zero]
  · rw [hx i hi, zero_mul]

private theorem rep_positive (hB : Polarized w a Q B)
    (hP : P.map (algebraMap ℚ ℂ) = rep m k w (Q.map (algebraMap ℚ ℂ)))
    {p : ℤ} {v : Vec (size r m k w)} (hv : v ∈ piece (tag m k w a) (rep m k w B) p)
    (hn : v ≠ 0) : 0 < (Complex.I ^ (2 * p) * pairing P v (star v)).re := by
  have hd : (rep m k w ((Q.map (algebraMap ℚ ℂ)).transpose *
      torusOperator w a B Complex.I)).PosDef :=
    (rho_posDef m k (weil_posDef hB)).submatrix (inj r m k w)
  have he := hd.dotProduct_mulVec_pos hn
  rw [rep_mul, rep_transpose, ← hP, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    rep_circle_piece m k hB.basis Complex.I_ne_zero (by simp) hv,
    smul_dotProduct, smul_eq_mul, ← pairing_eq_dotProduct] at he
  exact (Complex.lt_def.mp he).1

/-- The induced rational pairing polarizes the weight-zero Hodge
structure on the retained tensor degrees. -/
theorem polarized (hB : Polarized w a Q B)
    (hP : P.map (algebraMap ℚ ℂ) = rep m k w (Q.map (algebraMap ℚ ℂ))) :
    Polarized 0 (tag m k w a) P (rep m k w B) := by
  refine ⟨rep_det m k w hB.basis, ?_, ?_, ?_, ?_, ?_⟩
  · have hq : (Q.map (algebraMap ℚ ℂ)).det ≠ 0 := by
      change ((algebraMap ℚ ℂ).mapMatrix Q).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero _).mpr hB.nondegenerate
    have hd := rep_det m k w hq
    rw [← hP] at hd
    change ((algebraMap ℚ ℂ).mapMatrix P).det ≠ 0 at hd
    rw [← RingHom.map_det] at hd
    exact (map_ne_zero _).mp hd
  · have he := rep_symmetric m k hB
    rw [← hP] at he
    intro i j
    rw [zpow_zero, one_mul]
    apply (algebraMap ℚ ℂ).injective
    exact congrArg (fun T => T i j) he
  · exact fun p _ h => rep_realForm m k hB p h
  · exact fun _ _ _ _ => rep_orthogonal m k hB hP
  · intro p v hv hn
    rw [sub_zero]
    exact rep_positive m k hB hP hv hn

end ZilberPink.Coordinates.Twist
