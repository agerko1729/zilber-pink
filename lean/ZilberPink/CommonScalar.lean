import ZilberPink.FlagEquationDegree
import ZilberPink.CoeffBound

/-!
# The common scalar stabilizer of integral tensors

Take pairwise minors of the concatenated vectors before
and after the action. On GL their vanishing gives one
nonzero scalar for the whole family, including the vacuous
case where every vector is zero. The equations have degree
at most the number of tensor slots and coefficient sizes
bounded quadratically in the vector coordinates.
-/

namespace ZilberPink.Coordinates.Tensor

open MvPolynomial

variable {r m k n : ℕ} {H : ℝ}

private abbrev Pol (r : ℕ) := MvPolynomial (Fin r × Fin r) ℤ

private noncomputable def ev (T : Mat r) := eval₂Hom (Int.castRingHom ℂ) (fun ij : Fin r × Fin r => T ij.1 ij.2)

private def Represents (f : Mat r → ℂ) (n : ℕ) : Prop :=
  ∃ p : Pol r, p.totalDegree ≤ n ∧ CoeffBound p 1 ∧ ∀ T, ev T p = f T

private theorem Represents.prod {I : Type} [Fintype I] {f : I → Mat r → ℂ}
    (h : ∀ i, Represents (f i) n) : Represents (fun T => ∏ i, f i T) (Fintype.card I * n) := by
  choose p hd hc he using h
  refine ⟨∏ i, p i, ?_, by simpa only [one_pow] using CoeffBound.prod hc, ?_⟩
  · apply (totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ _ : I, n := Finset.sum_le_sum fun i _ => hd i
      _ = _ := by simp
  · intro T
    simp only [map_prod, he]

private theorem Represents.zero (n : ℕ) : Represents (fun _ : Mat r => 0) n :=
  ⟨0, by simp, CoeffBound.zero zero_le_one, fun _ => map_zero _⟩

private theorem represents_entry (s t : Word r m k) :
    Represents (fun T => rho m k T s t) (k * m) := by
  have hp (i j : Option (Fin r)) : Represents (fun T => pad T i j) 1 := by
    cases i <;> cases j
    · exact ⟨1, by simp, CoeffBound.one, fun _ => map_one _⟩
    · exact Represents.zero 1
    · exact Represents.zero 1
    · rename_i i j
      exact ⟨X (i, j), by simp, CoeffBound.var _, fun _ => eval₂_X ..⟩
  have hb (i j : Slot r m × Slot r m) : Represents (fun T => Stack.block (act m T) i j) m := by
    unfold Stack.block
    split
    · simpa only [Fintype.card_fin, mul_one, act] using Represents.prod (fun l => hp (i.1 l) (j.1 l))
    · exact Represents.zero m
  simpa only [Fintype.card_fin, rho, Plucker.power] using Represents.prod (fun l => hb (s l) (t l))

private theorem degree_mul_const {p : Pol r} (hd : p.totalDegree ≤ n) (a : ℤ) :
    (p * C a).totalDegree ≤ n := by
  apply (totalDegree_mul ..).trans
  simpa only [totalDegree_C, add_zero] using hd

private theorem exists_component_equation {v : Word r m k → ℂ} (hi : IntegralVec v)
    (hv : ∀ t, ‖v t‖ ≤ H) (s : Word r m k) :
    ∃ p : Pol r, p.totalDegree ≤ k * m ∧ CoeffBound p (Fintype.card (Word r m k) * H) ∧
      ∀ T, ev T p = (rho m k T).mulVec v s := by
  choose u hu using hi
  choose p hd hc he using represents_entry s
  have h (t) : CoeffBound (p t * C (u t)) H := by
    have hb : ‖(u t : ℂ)‖ ≤ H := by rw [hu]; exact hv t
    simpa only [one_mul] using (hc t).mul (CoeffBound.const hb)
  refine ⟨∑ t, p t * C (u t), totalDegree_finsetSum_le (fun t _ => degree_mul_const (hd t) _),
    CoeffBound.sum h, fun T => ?_⟩
  have hh (t) : ev T (C (u t)) = v t := (eval₂_C ..).trans (hu t)
  simp only [map_sum, map_mul, he, hh, Matrix.mulVec, dotProduct]

private theorem common_scalar_iff (b : Fin n → Word r m k → ℂ) (T : Mat r) (hT : T.det ≠ 0) :
    (∃ c : ℂ, c ≠ 0 ∧ ∀ i, (rho m k T).mulVec (b i) = c • b i) ↔
      ∀ i s j t, (rho m k T).mulVec (b i) s * b j t = (rho m k T).mulVec (b j) t * b i s := by
  constructor
  · rintro ⟨c, _, hc⟩ i s j t
    rw [hc, hc]
    exact mul_right_comm _ _ _
  · intro h
    by_cases hz : ∀ i s, b i s = 0
    · refine ⟨1, one_ne_zero, fun i => ?_⟩
      rw [show b i = 0 from funext (hz i), Matrix.mulVec_zero, smul_zero]
    push Not at hz
    obtain ⟨j, t, ht⟩ := hz
    let c := (rho m k T).mulVec (b j) t / b j t
    have hc (i) : (rho m k T).mulVec (b i) = c • b i := by
      funext s
      change _ = ((rho m k T).mulVec (b j) t / b j t) * b i s
      rw [div_mul_eq_mul_div, ← h i s j t, mul_div_cancel_right₀ _ ht]
    refine ⟨c, ?_, hc⟩
    intro he
    have hh := congrArg (rho m k T⁻¹).mulVec (hc j)
    rw [he, zero_smul, Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← rho_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT), rho_one, Matrix.one_mulVec] at hh
    exact ht (congrFun hh t)

theorem bounded_common_scalar_equations (b : Fin n → Word r m k → ℂ)
    (hi : ∀ i, IntegralVec (b i)) (hb : ∀ i s, ‖b i s‖ ≤ H) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ),
      E.card ≤ (n * Fintype.card (Word r m k)) ^ 2 ∧ (∀ p ∈ E, p.totalDegree ≤ k * m) ∧
      (∀ p ∈ E, CoeffBound p (2 * Fintype.card (Word r m k) * H ^ 2)) ∧
      ∀ T : Mat r, T.det ≠ 0 →
        ((∃ c : ℂ, c ≠ 0 ∧ ∀ i, (rho m k T).mulVec (b i) = c • b i) ↔
          ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => T ij.1 ij.2) p = 0) := by
  classical
  choose u hu using fun i s => hi i s
  choose p hd hc he using fun i s => exists_component_equation (hi i) (hb i) s
  let J := Fin n × Word r m k
  let L (i j : J) := p i.1 i.2 * C (u j.1 j.2)
  let F (q : J × J) := L q.1 q.2 - L q.2 q.1
  have hl (i j : J) : CoeffBound (L i j) (Fintype.card (Word r m k) * H * H) :=
    (hc i.1 i.2).mul (CoeffBound.const (by rw [hu]; exact hb _ _))
  have heval (T : Mat r) (i j : J) : ev T (L i j) = (rho m k T).mulVec (b i.1) i.2 * b j.1 j.2 := by
    rw [show L i j = p i.1 i.2 * C (u j.1 j.2) from rfl, map_mul, he,
      show ev T (C (u j.1 j.2)) = b j.1 j.2 from (eval₂_C ..).trans (hu _ _)]
  refine ⟨Finset.univ.image F, ?_, ?_, ?_, fun T hT => ?_⟩
  · apply Finset.card_image_le.trans_eq
    simp only [J, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two]
  · intro q hq
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hq
    exact (totalDegree_sub ..).trans (max_le (degree_mul_const (hd _ _) _) (degree_mul_const (hd _ _) _))
  · intro q hq
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hq
    change CoeffBound (L i j - L j i) _
    rw [sub_eq_add_neg]
    exact ((hl i j).add (hl j i).neg).mono (le_of_eq (by ring))
  · rw [common_scalar_iff b T hT]
    change _ ↔ ∀ q ∈ Finset.univ.image F, ev T q = 0
    simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies, F, map_sub, heval, sub_eq_zero,
      J, Prod.forall]

theorem rational_common_scalar (b : Fin n → Word r m k → ℂ) (hb : ∀ i, IntegralVec (b i)) :
    RationalGroup {T : Mat r | T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ i, (rho m k T).mulVec (b i) = c • b i} := by
  have h (i s) : ‖b i s‖ ≤ ‖b‖ := (norm_le_pi_norm (b i) s).trans (norm_le_pi_norm b i)
  obtain ⟨E, _, _, _, he⟩ := bounded_common_scalar_equations b hb h
  constructor
  · refine ⟨MvPolynomial.map (Int.castRingHom ℚ) '' (E : Set (Pol r)), ?_⟩
    have hf : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
    ext T
    simp only [Set.mem_setOf_eq, Set.forall_mem_image, Finset.mem_coe, eval₂_map, hf]
    exact and_congr_right (he T)
  · exact ⟨by simp, 1, one_ne_zero, by simp⟩
  · rintro T ⟨hT, c, hc, he⟩ S ⟨hS, d, hd, hf⟩
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hT hS, d * c, mul_ne_zero hd hc, fun i => ?_⟩
    rw [rho_mul, ← Matrix.mulVec_mulVec, hf, Matrix.mulVec_smul, he, smul_smul]
  · rintro T ⟨hT, c, hc, he⟩
    have hu := isUnit_iff_ne_zero.mpr hT
    refine ⟨T⁻¹, ⟨(T.isUnit_nonsing_inv_det hu).ne_zero, c⁻¹, inv_ne_zero hc, fun i => ?_⟩,
      T.mul_nonsing_inv hu, T.nonsing_inv_mul hu⟩
    have h := congrArg (rho m k T⁻¹).mulVec (he i)
    rw [Matrix.mulVec_mulVec, ← rho_mul, T.nonsing_inv_mul hu, rho_one, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h
    exact (inv_smul_smul₀ hc _).symm.trans (congrArg (c⁻¹ • ·) h.symm)

/-- Integral equations in matrix entries for the detected group itself. -/
theorem LineDetector.bounded_integral_equations {G : Set (Mat r)} (D : LineDetector G)
    (hm : D.m ≤ m) (hk : D.k ≤ k) (hH : 0 ≤ H) (hv : ∀ s, ‖D.v s‖ ≤ H) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ),
      E.card ≤ Fintype.card (Word r m k) ^ 2 ∧ (∀ p ∈ E, p.totalDegree ≤ k * m) ∧
      (∀ p ∈ E, CoeffBound p (2 * Fintype.card (Word r m k) * H ^ 2)) ∧
      G = {T | T.det ≠ 0 ∧ ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => T ij.1 ij.2) p = 0} := by
  let b := fun _ : Fin 1 => D.v
  obtain ⟨E, hE, hd, hc, he⟩ := bounded_common_scalar_equations b (fun _ => D.integral) (fun _ => hv)
  have hp : (r + 1) ^ D.m ≤ (r + 1) ^ m := Nat.pow_le_pow_right (by omega) hm
  have hcard : Fintype.card (Word r D.m D.k) ≤ Fintype.card (Word r m k) := by
    simp only [card_word]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul hp hp) _).trans (Nat.pow_le_pow_right (by positivity) hk)
  rw [one_mul] at hE
  refine ⟨E, hE.trans (Nat.pow_le_pow_left hcard _), fun p hp => (hd p hp).trans (Nat.mul_le_mul hk hm),
    fun p hp => (hc p hp).mono ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity))
      (pow_nonneg hH _)
  · ext T
    rw [D.detects]
    refine and_congr_right fun ht => ?_
    simpa only [b, forall_const] using he T ht

end ZilberPink.Coordinates.Tensor
