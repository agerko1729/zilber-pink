import ZilberPink.FlagCoeffBound

/-!
# Heights of flag equations with a supplied Lie spanning family

The coefficient estimate separates the contributions from
the detector and from the Lie matrices. It is uniform over
all frames, weight labels and filtered rank thresholds.
-/

namespace ZilberPink.Coordinates

open MvPolynomial Tensor

variable {r l m k : ℕ} {G : Set (Mat r)} {H L : ℝ}
  {T : Fin l → Matrix (Fin r) (Fin r) ℤ}

theorem RationalGroup.rank_equations_of_height (hG : RationalGroup G) (a : Fin r → ℤ) (n : ℤ)
    (hl : l ≤ r * r) (hs : Submodule.span ℂ (Set.range (fun t => (T t).map (Int.castRingHom ℂ))) = lieSpace hG)
    (hT : ∀ i j k, ‖(T i j k : ℂ)‖ ≤ L) (hL : 1 ≤ L) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ),
      E.card ≤ (r * r * (r * r) + 1) ^ (r * r) ∧ (∀ p ∈ E, p.totalDegree ≤ r * r * (r + 1)) ∧
      (∀ p ∈ E, CoeffBound p (rankFactor r * L ^ (r * r))) ∧
      ∀ B : Mat r, B.det ≠ 0 → (Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ n ↔
        ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0) := by
  classical
  by_cases hn : (↑(r * r) : ℤ) ≤ n
  · refine ⟨∅, by simp, by simp, by simp, fun B _ => ?_⟩
    have hd : Module.finrank ℂ (Mat r) = r * r := by simp [Mat, Module.finrank_matrix]
    have ht := (lieSpace hG).finrank_le.trans_eq hd
    have hh : Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ n := by
      unfold Filtered.rank
      omega
    simp [hh]
  have ht : (n + 1).toNat ≤ r * r := by omega
  refine ⟨filteredRankEquations a T n, ?_, ?_, fun _ hp => filteredRankEquations_bound a hT hL ht hp, ?_⟩
  · have h : r * r * l ≤ r * r * (r * r) + 1 := (Nat.mul_le_mul_left _ hl).trans (Nat.le_add_right _ _)
    exact ((card_filteredRankEquations a T n).trans (Nat.pow_le_pow_left h _)).trans
      (Nat.pow_le_pow_right (by positivity) ht)
  · exact fun _ hp => (degree_filteredRankEquations a T n hp).trans (Nat.mul_le_mul_right _ ht)
  · intro B hB
    rw [← hs]
    exact filtered_rank_le_iff_equations a (Int.castRingHom ℂ) T hB n

theorem Tensor.LineDetector.flag_equations_of_height (D : LineDetector G) (hG : RationalGroup G)
    (w : ℤ) (a : Fin r → ℤ) (n : ℤ) (hm : D.m ≤ m) (hk : D.k ≤ k)
    (hH : 0 ≤ H) (hv : ∀ s, ‖D.v s‖ ≤ H)
    (hl : l ≤ r * r) (hs : Submodule.span ℂ (Set.range (fun t => (T t).map (Int.castRingHom ℂ))) = lieSpace hG)
    (hT : ∀ i j k, ‖(T i j k : ℂ)‖ ≤ L) (hL : 1 ≤ L) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ),
      E.card ≤ flagEquationCount r m k ∧ (∀ p ∈ E, p.totalDegree ≤ flagEquationDegree r m k) ∧
      (∀ p ∈ E, CoeffBound p (max (tensorFactor r m k * H) (rankFactor r * L ^ (r * r)))) ∧
      ∀ B : Mat r, B.det ≠ 0 →
      ((∀ s, weight w a s < 0 → (rho D.m D.k B⁻¹).mulVec D.v s = 0) ∧
        Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ n ↔
        ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0) := by
  classical
  choose v he using D.integral
  let S := Finset.univ.filter (fun s : Word r D.m D.k => weight w a s < 0)
  let E := S.image (tensorNumerator v)
  obtain ⟨R, hR, hd, hcoef, hr⟩ := hG.rank_equations_of_height a n hl hs hT hL
  have hp : (r + 1) ^ D.m ≤ (r + 1) ^ m := Nat.pow_le_pow_right (by omega) hm
  have hE : E.card ≤ ((r + 1) ^ D.m * (r + 1) ^ D.m) ^ D.k :=
    Finset.card_image_le.trans ((Finset.card_le_univ S).trans_eq card_word)
  have hcard : E.card ≤ ((r + 1) ^ m * (r + 1) ^ m) ^ k :=
    (hE.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hp hp) _)).trans (Nat.pow_le_pow_right (by positivity) hk)
  refine ⟨E ∪ R, (Finset.card_union_le E R).trans (Nat.add_le_add hcard hR), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
      exact ((degree_tensorNumerator _ _).trans
        (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ hm))).trans (le_max_left _ _)
    · exact (hd p hp).trans (le_max_right _ _)
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
      have hv' : ∀ s, ‖(v s : ℂ)‖ ≤ H := by simpa only [he] using hv
      have hh : (tensorFactor r D.m D.k : ℝ) ≤ tensorFactor r m k := Nat.cast_le.mpr (tensorFactor_mono hm hk)
      exact (tensorNumerator_bound hv' s).mono ((mul_le_mul_of_nonneg_right hh hH).trans (le_max_left _ _))
    · exact (hcoef p hp).mono (le_max_right _ _)
  · intro B hB
    have he' : (fun s => (v s : ℂ)) = D.v := funext he
    rw [hr B hB, Finset.forall_mem_union]
    simp only [E, Finset.forall_mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
      eval_tensorNumerator _ _ hB, he', mul_eq_zero, or_iff_right (pow_ne_zero _ hB)]

end ZilberPink.Coordinates
