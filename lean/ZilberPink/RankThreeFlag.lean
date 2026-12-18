import ZilberPink.DomainBound
import ZilberPink.Similitude

/-!
# Orbit dimensions for symmetric polarizations

Lowering the filtration is detected by pairing the transformed
columns with columns whose Hodge indices give a sum above the weight.
For infinitesimal similitudes of a symmetric form, these entries are
antisymmetric. In rank three at most one unordered pair remains.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

/-- Matrix of the polarization on the frame columns. -/
noncomputable def gram (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) : Mat r :=
  B.transpose * Q.map (algebraMap ℚ ℂ) * B

private theorem gram_det (hB : Polarized w a Q B) : (gram Q B).det ≠ 0 := by
  have hq : (Q.map (algebraMap ℚ ℂ)).det ≠ 0 := by
    change ((algebraMap ℚ ℂ).mapMatrix Q).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr hB.nondegenerate
  rw [gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hB.basis hq) hB.basis

theorem gram_zero (hB : Polarized w a Q B) {i j : Fin r} (h : a i + a j ≠ w) :
    gram Q B i j = 0 := by
  have hh := hB.orthogonal _ _ _ _ (column_in_piece a B i) (column_in_piece a B j) h
  rw [pairing_eq_dotProduct] at hh
  rw [gram, mul_assoc]
  exact hh

theorem Polarized.exists_complement (hB : Polarized w a Q B) (i : Fin r) :
    ∃ j, a i + a j = w := by
  by_contra! h
  exact gram_det hB (Matrix.det_eq_zero_of_row_eq_zero i fun j => gram_zero hB (h j))

/-- Pairs of distinct basis indices whose sum of Hodge indices exceeds
the weight. Each unordered pair is counted once. -/
def highPairs (w : ℤ) (a : Fin r → ℤ) : Finset (Fin r × Fin r) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2 ∧ w < a ij.1 + a ij.2)

private noncomputable def pairedEntries (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (B : Mat r) : Mat r →ₗ[ℂ] (highPairs w a → ℂ) where
  toFun T ij := (B.transpose * Q.map (algebraMap ℚ ℂ) * T * B) ij.val.1 ij.val.2
  map_add' T U := by funext ij; simp [mul_add, add_mul]
  map_smul' c T := by funext ij; simp

/-- The Gram matrix pairs complementary indices. Vanishing of the high
entries of the product thus forces all lowering entries to vanish. -/
theorem lower_zero_of_gram (hB : Polarized w a Q B) (U : Mat r)
    (hz : ∀ i j, w < a i + a j → (gram Q B * U) i j = 0)
    {i j : Fin r} (hij : a i < a j) : U i j = 0 := by
  let x : Vec r := fun k => if a k < a j then U k j else 0
  have hx : (gram Q B).mulVec x = 0 := by
    funext l
    change (∑ k, gram Q B l k * x k) = 0
    by_cases hl : w < a l + a j
    · rw [← hz l j hl, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : a k < a j
      · simp only [x, if_pos hk]
      · rw [gram_zero hB (by omega : a l + a k ≠ w), zero_mul, zero_mul]
    · apply Finset.sum_eq_zero
      intro k _
      by_cases hk : a k < a j
      · rw [gram_zero hB (by omega : a l + a k ≠ w), zero_mul]
      · simp only [x, if_neg hk, mul_zero]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (gram_det hB))
  have he : x = 0 := Matrix.mulVec_injective_of_isUnit hu (hx.trans (Matrix.mulVec_zero _).symm)
  simpa only [x, if_pos hij, Pi.zero_apply] using congrFun he i

private theorem pairedEntries_ker (hB : Polarized w a Q B) (hQ : Q.transpose = Q)
    {T : Mat r} {c : ℂ}
    (hT : T.transpose * Q.map (algebraMap ℚ ℂ) + Q.map (algebraMap ℚ ℂ) * T =
      c • Q.map (algebraMap ℚ ℂ)) (hz : pairedEntries w a Q B T = 0) :
    T ∈ parabolic a B := by
  let P := Q.map (algebraMap ℚ ℂ)
  let N := B.transpose * P * T * B
  have hs : P.transpose = P := congrArg (fun R => R.map (algebraMap ℚ ℂ)) hQ
  have hN : N.transpose + N = c • gram Q B := by
    have h := congrArg (fun R : Mat r => B.transpose * R * B) hT
    change B.transpose * (T.transpose * P + P * T) * B = B.transpose * (c • P) * B at h
    change N.transpose + N = c • (B.transpose * P * B)
    simpa only [N, Matrix.transpose_mul, Matrix.transpose_transpose, hs, mul_add, add_mul,
      mul_assoc, mul_smul_comm, smul_mul_assoc] using h
  have ho (i j : Fin r) (ho : i < j) (ha : w < a i + a j) : N i j = 0 :=
    congrFun hz ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, ha⟩⟩
  have hn (i j : Fin r) (ha : w < a i + a j) : N i j = 0 := by
    have he := congrArg (fun R : Mat r => R i j) hN
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
      gram_zero hB ha.ne', smul_zero] at he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ho i j hij ha
    · rw [← two_mul] at he
      exact (mul_eq_zero.mp he).resolve_left two_ne_zero
    · rwa [ho j i hji (by omega), zero_add] at he
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  have he : gram Q B * (B⁻¹ * T * B) = N := by
    unfold N gram P
    simp only [mul_assoc]
    rw [← mul_assoc B B⁻¹, B.mul_nonsing_inv hu, one_mul]
  apply (lowerCoordinates_eq_zero_iff a B T hu).mp
  funext ij
  apply lower_zero_of_gram hB (B⁻¹ * T * B) _ (Finset.mem_filter.mp ij.property).2
  rw [he]
  exact hn

/-- A bound valid for every subspace of infinitesimal similitudes of
a symmetric polarization. -/
theorem similitude_rank_le_highPairs (hB : Polarized w a Q B) (hQ : Q.transpose = Q)
    (L : Submodule ℂ (Mat r))
    (hL : ∀ T ∈ L, ∃ c : ℂ, T.transpose * Q.map (algebraMap ℚ ℂ) +
      Q.map (algebraMap ℚ ℂ) * T = c • Q.map (algebraMap ℚ ℂ)) :
    Filtered.rank (parabolicSpace a B) L ≤ (highPairs w a).card := by
  let f := pairedEntries w a Q B
  have hk : L ⊓ f.ker ≤ L ⊓ parabolicSpace a B := by
    rintro T ⟨ht, hz⟩
    obtain ⟨c, hc⟩ := hL T ht
    exact ⟨ht, pairedEntries_ker hB hQ hc hz⟩
  have h := Filtered.map_add_kernel f L
  have hle := Submodule.finrank_mono hk
  have hd := (L.map f).finrank_le
  rw [Module.finrank_pi, Fintype.card_coe] at hd
  unfold Filtered.rank
  omega

variable {b : Fin 3 → ℤ} {R : Matrix (Fin 3) (Fin 3) ℚ} {D : Mat 3}

/-- In rank three parity and nondegeneracy force the polarization
to be symmetric. -/
theorem Polarized.symmetric_three (h : Polarized w b R D) : R.transpose = R := by
  let c := (-1 : ℚ) ^ w
  have hc : c * c = 1 := by
    unfold c
    rw [← mul_zpow]
    simp
  have hc3 : c ^ 3 = c := by rw [pow_succ, pow_two, hc, one_mul]
  have he : R = c • R.transpose := Matrix.ext h.parity
  have hd := congrArg Matrix.det he
  rw [Matrix.det_smul, Fintype.card_fin, hc3, Matrix.det_transpose] at hd
  have h1 : c = 1 := mul_right_cancel₀ h.nondegenerate (hd.symm.trans (one_mul _).symm)
  rw [h1, one_smul] at he
  exact he.symm

/-- If two different pairs were high, their shared index would have to
be its own complement. Neither other index could then have a complement. -/
theorem highPairs_three (h : Polarized w b R D) : (highPairs w b).card ≤ 1 := by
  have hc (i : Fin 3) : b i + b 0 = w ∨ b i + b 1 = w ∨ b i + b 2 = w := by
    obtain ⟨j, hj⟩ := h.exists_complement i
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have hs (i j : Fin 3) (hij : i < j) :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  apply Finset.card_le_one.mpr
  rintro ⟨i, j⟩ hij ⟨p, q⟩ hpq
  simp only [highPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij hpq
  rcases hs i j hij.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hs p q hpq.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | rfl | exfalso; omega

theorem similitude_rank_le_one_three (h : Polarized w b R D) (L : Submodule ℂ (Mat 3))
    (hL : ∀ T ∈ L, ∃ c : ℂ, T.transpose * R.map (algebraMap ℚ ℂ) +
      R.map (algebraMap ℚ ℂ) * T = c • R.map (algebraMap ℚ ℂ)) :
    Filtered.rank (parabolicSpace b D) L ≤ 1 :=
  (similitude_rank_le_highPairs h h.symmetric_three L hL).trans
    (Int.ofNat_le.mpr (highPairs_three h))

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M 3)

theorem pointOrbitRank_le_one_three (x : X) : V.pointOrbitRank x ≤ 1 := by
  have h := V.polarized x x (V.covers x)
  exact similitude_rank_le_one_three h (V.pointLieSpace x)
    (fun _ hT => lie_pointGroup_similitude h hT)

/-- An arbitrary rank-three variation has domain dimension at most one. -/
theorem domain_le_one_three [IrreducibleSpace X] (Z : Subvariety X) : V.data.a Z ≤ 1 := by
  obtain ⟨x, _, hx⟩ := (V.domain_isGreatest Z).1
  rw [← hx]
  exact V.pointOrbitRank_le_one_three x

end Variation
end ZilberPink.Coordinates
