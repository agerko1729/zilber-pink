import ZilberPink.FlagEquationDegree

/-!
# Uniform bounds for integral flag equations

Any upper bounds on the two tensor indices suffice. Neither
the coefficients of the detector and the Lie basis nor the
central frame enter the degree and cardinality estimates.
-/

namespace ZilberPink.Coordinates

open MvPolynomial Tensor

variable {r : ℕ} {G : Set (Mat r)}

theorem RationalGroup.bounded_integral_rank_equations (hG : RationalGroup G) (a : Fin r → ℤ) (n : ℤ) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ),
      E.card ≤ (r * r * (r * r) + 1) ^ (r * r) ∧ (∀ p ∈ E, p.totalDegree ≤ r * r * (r + 1)) ∧
      ∀ B : Mat r, B.det ≠ 0 → (Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ n ↔
        ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0) := by
  classical
  have hd : Module.finrank ℂ (Mat r) = r * r := by simp [Mat, Module.finrank_matrix]
  by_cases hn : (↑(r * r) : ℤ) ≤ n
  · refine ⟨∅, by simp, by simp, fun B _ => ?_⟩
    have ht := (lieSpace hG).finrank_le.trans_eq hd
    have hh : Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ n := by
      unfold Filtered.rank
      omega
    simp [hh]
  have ht : (n + 1).toNat ≤ r * r := by omega
  obtain ⟨l, b, hli, hb, hi⟩ := hG.integral_lie_basis
  have hl : l ≤ r * r := by simpa only [Fintype.card_fin, hd] using hli.fintype_card_le_finrank
  choose A hA using fun t i j => hi t i j
  let T : Fin l → Matrix (Fin r) (Fin r) ℤ := A
  have he : (fun t => (T t).map (Int.castRingHom ℂ)) = b :=
    funext fun t => Matrix.ext (hA t)
  refine ⟨filteredRankEquations a T n, ?_, ?_, fun B hB => ?_⟩
  · have h : r * r * l ≤ r * r * (r * r) + 1 := (Nat.mul_le_mul_left _ hl).trans (Nat.le_add_right _ _)
    exact ((card_filteredRankEquations a T n).trans (Nat.pow_le_pow_left h _)).trans
      (Nat.pow_le_pow_right (by positivity) ht)
  · exact fun _ hp => (degree_filteredRankEquations a T n hp).trans (Nat.mul_le_mul_right _ ht)
  · rw [← hb, ← he]
    exact filtered_rank_le_iff_equations a (Int.castRingHom ℂ) T hB n

def flagEquationDegree (r m k : ℕ) : ℕ := max (k * (m * r)) (r * r * (r + 1))

def flagEquationCount (r m k : ℕ) : ℕ :=
  ((r + 1) ^ m * (r + 1) ^ m) ^ k + (r * r * (r * r) + 1) ^ (r * r)

/-- The combined detector and filtered-rank test on every invertible
frame. Only the matrix size and upper bounds on the two tensor
indices enter the degree and number of equations. -/
theorem Tensor.LineDetector.bounded_integral_flag_equations (D : LineDetector G) (hG : RationalGroup G)
    (w : ℤ) (a : Fin r → ℤ) (n : ℤ) {m k : ℕ} (hm : D.m ≤ m) (hk : D.k ≤ k) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ),
      E.card ≤ flagEquationCount r m k ∧ (∀ p ∈ E, p.totalDegree ≤ flagEquationDegree r m k) ∧
      ∀ B : Mat r, B.det ≠ 0 →
      ((∀ s, weight w a s < 0 → (rho D.m D.k B⁻¹).mulVec D.v s = 0) ∧
        Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ n ↔
        ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0) := by
  classical
  obtain ⟨E, hE, hd, he⟩ := bounded_integral_weight_equations D.integral w a 0
  obtain ⟨R, hR, hd', hr⟩ := hG.bounded_integral_rank_equations a n
  have hp : (r + 1) ^ D.m ≤ (r + 1) ^ m := Nat.pow_le_pow_right (by omega) hm
  have hcard : E.card ≤ ((r + 1) ^ m * (r + 1) ^ m) ^ k :=
    (hE.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hp hp) _)).trans (Nat.pow_le_pow_right (by positivity) hk)
  refine ⟨E ∪ R, (Finset.card_union_le E R).trans (Nat.add_le_add hcard hR), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ((hd p hp).trans (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ hm))).trans (le_max_left _ _)
    · exact (hd' p hp).trans (le_max_right _ _)
  · intro B hB
    rw [he B hB, hr B hB, Finset.forall_mem_union]

end ZilberPink.Coordinates
