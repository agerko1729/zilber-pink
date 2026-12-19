import ZilberPink.ACVControl

/-!
# A convergent choice of representatives for bounded splittings
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Filter Matrix PuncturedLine DiskMetric Metric
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q R : Matrix (Fin r) (Fin r) ℚ}
    {N A B : Mat r} {F : ℕ → Mat r} {P : ℕ → Matrix (Fin r) (Fin r) ℚ}
    {L : Ultrafilter ℕ}

private theorem parts_align (hA : Polarized w a Q A) (hB : Polarized w a R B)
    (ha : (align a (parts a A) (parts a B)).det ≠ 0) :
    parts a (align a (parts a A) (parts a B) * B) = parts a A := by
  let T := parts a A
  let S := parts a B
  have ht := splits_parts hA
  have hs := splits_parts hB
  have he (q) : T q * align a T S = align a T S * S q := by
    unfold align
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← mul_assoc,mul_assoc (T p),ht.mul,hs.mul]
    by_cases h : p = q
    · subst p; simp [T,S]
    simp [h,Ne.symm h]
  funext p
  rw [parts_conjugate,← he,mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),mul_one]

private theorem exists_aligned (hB : ∀ᶠ n in (L:Filter ℕ), Polarized w a (P n) (F n))
    {C : ℝ} (h : ∀ᶠ n in (L:Filter ℕ), ∀ p, ‖parts a (F n) p‖ ≤ C) :
    ∃ (B : Mat r) (G : ℕ → Mat r), B.det ≠ 0 ∧ Tendsto G (L:Filter ℕ) (𝓝 B) ∧
      ∀ᶠ n in (L:Filter ℕ), (G n).det ≠ 0 ∧ parts a (G n) = parts a (F n) := by
  let f := fun n => parts a (F n)
  let K := {T : ℤ → Mat r | ∀ p, T p ∈ closedBall 0 C}
  have hk : IsCompact K := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hf : ∀ᶠ n in (L:Filter ℕ), f n ∈ K := h.mono fun _ hn p => by simpa using hn p
  obtain ⟨S,_,hs⟩ := hk.ultrafilter_le_nhds (L.map f) (le_principal_iff.mpr hf)
  change Tendsto f (L:Filter ℕ) (𝓝 S) at hs
  have ht : align a S S = 1 := by
    refine isClosed_singleton.mem_of_tendsto
      (((continuous_align a).tendsto (S,S)).comp (hs.prodMk_nhds hs)) ?_
    exact hB.mono fun n hn => (splits_parts hn).align_self
  have hc : Continuous (align a S) := (continuous_align a).comp (continuous_const.prodMk continuous_id)
  have hd : (align a S S).det ≠ 0 := by rw [ht,det_one]; exact one_ne_zero
  obtain ⟨j,hj,hj'⟩ := (hB.and (hs.eventually (hc.matrix_det.continuousAt.eventually_ne hd))).exists
  let b := align a S (f j) * F j
  let g := fun n => align a (f n) (f j) * F j
  have hb : b.det ≠ 0 := by rw [show b = _ * _ from rfl,det_mul]; exact mul_ne_zero hj' hj.basis
  have hg : Tendsto g (L:Filter ℕ) (𝓝 b) :=
    (((continuous_align a).tendsto (S,f j)).comp (hs.prodMk_nhds tendsto_const_nhds)).mul_const _
  refine ⟨b,g,hb,hg,?_⟩
  filter_upwards [hB,hg.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hb)] with n hn hd
  refine ⟨hd,parts_align hn hj ?_⟩
  intro he
  apply hd
  change (align a (parts a (F n)) (parts a (F j)) * F j).det = 0
  rw [det_mul,he,zero_mul]

theorem Chains.exists_cluster (D : Chains N) {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n in (L:Filter ℕ), Polarized w a (P n) (F n) ∧
      ∀ u, D.normSq 1 u ≤ C * sq w a (P n) (F n) u ∧ sq w a (P n) (F n) u ≤ C * D.normSq 1 u) :
    ∃ (B : Mat r) (G : ℕ → Mat r), B.det ≠ 0 ∧ Tendsto G (L:Filter ℕ) (𝓝 B) ∧
      ∀ᶠ n in (L:Filter ℕ), (G n).det ≠ 0 ∧ parts a (G n) = parts a (F n) := by
  let u := fun j : Fin r => (Pi.single j 1 : Vec r)
  let M := fun j => (C * (C * D.normSq 1 (u j)) + 1) * ∑ s, ‖D.B s‖
  obtain ⟨R,hR⟩ := (Set.finite_range M).bddAbove
  refine exists_aligned (h.mono fun _ hn => hn.1) (C := max R 0) ?_
  filter_upwards [h] with n hn p
  have hM := le_max_right R 0
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun i => (pi_norm_le_iff_of_nonneg hM).mpr fun j => ?_
  let v := (parts a (F n) p).mulVec (u j)
  have he : v i = parts a (F n) p i j := by simp [v,u]
  rw [← he]
  refine ((norm_le_pi_norm v i).trans (D.norm_bound v)).trans ((?_ : _ ≤ M j).trans
    ((hR (Set.mem_range_self j)).trans (le_max_left ..)))
  refine mul_le_mul_of_nonneg_right (add_le_add_left ?_ 1) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  exact (hn.2 v).1.trans (mul_le_mul_of_nonneg_left ((sq_parts hn.1 (u j) p).trans (hn.2 (u j)).2) hC.le)

end ZilberPink.Coordinates.WeightEstimate
