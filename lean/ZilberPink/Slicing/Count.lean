import ZilberPink.BoundaryCount.Conclusion
import ZilberPink.Slicing.Sections

/-!
# Counting grading certificates and divisors

## Counting grading certificates on a possibly singular curve

The loss is relative to the curve. The constant can depend on the
curve and includes the points outside its smooth dense piece.
-/

namespace ZilberPink.Coordinates.Variation
open Set
noncomputable section
variable {B : ModelObj} {r : ℕ}

theorem count_certificates_on (V : Variation B.M r) (T : Subvariety B.X)
    (hd : sdim T ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      let S := {x ∈ (T : Set B.X) | GradingProjector.Cert V x n (V.data.a T - 2)}
      S.Finite ∧ (S.ncard : ℝ) ≤ C*(n : ℝ)^ε := by
  obtain ⟨P⟩ := B.exists_smoothPiece T
  let W := V.pullback P.regular
  have hp : sdim (whole P.B.X) ≤ 1 := by
    rw [←P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn, P.image_of_whole]
    exact hd
  have ha : W.data.a (whole P.B.X) = V.data.a T :=
    ((V.pullback_ranks P.regular B.smooth _).2).trans (congrArg V.data.a P.image_of_whole)
  let E := (T : Set B.X) ∩ P.Uᶜ
  have he : E.Finite := by
    apply B.M.finite_proper_curve hd (T.isClosed.inter P.isOpen.isClosed_compl) inter_subset_left
    obtain ⟨x, hx, hy⟩ := P.nonempty
    exact fun h => (h hy).2 hx
  obtain ⟨C, hC, h⟩ := W.count_certificates hp ε hε
  refine ⟨C + E.ncard, by positivity, ?_⟩
  intro n hn S
  let R := {t | GradingProjector.Cert W t n (W.data.a (whole P.B.X) - 2)}
  obtain ⟨hf, hb⟩ := h n hn
  have hs : S ⊆ P.val '' R ∪ E := by
    rintro x ⟨hx, ht⟩
    by_cases hu : x ∈ P.U
    · obtain ⟨t, rfl⟩ := P.range_val.symm.subset ⟨hu, hx⟩
      left
      refine mem_image_of_mem P.val ?_
      change GradingProjector.Cert W t n _
      rw [ha]
      exact ht
    · exact .inr ⟨hx, hu⟩
  have hi := (hf.image P.val).union he
  refine ⟨hi.subset hs, ?_⟩
  have hk : S.ncard ≤ R.ncard + E.ncard := (ncard_le_ncard hs hi).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_right (ncard_image_le hf) _))
  have hn' : 1 ≤ (n:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  calc
    (S.ncard : ℝ) ≤ (R.ncard : ℝ) + E.ncard := by exact_mod_cast hk
    _ ≤ C*(n:ℝ)^ε + E.ncard*(n:ℝ)^ε := add_le_add hb (le_mul_of_one_le_right (by positivity) hn')
    _ = (C + E.ncard)*(n:ℝ)^ε := (add_mul _ _ _).symm

end
end ZilberPink.Coordinates.Variation

/-!
## Counting divisors of orbit loss at least two

Fix the finite family of transverse curves before choosing a height
cutoff. The full projector on a divisor certifies the required loss
at its sample point. Injectivity bounds the number of divisors by
the sum of the counts on these curves.
-/

namespace ZilberPink.Coordinates.Slicing

open Set RationalAdvance
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- A global subpower bound by the least clearing denominator of
the full Lie projector at generic rank on the divisor. -/
theorem count_denominator (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {Z ∈ lossTwo (B := B) V | (lieDenominator V Z : ℝ) ≤ H}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * H ^ ε := by
  classical
  obtain ⟨F, hF, hd, f, hi, hf⟩ := exists_sections (B := B) V
  letI := hF.fintype
  choose C hc h using fun T : F => V.count_certificates_on T.val (hd T T.property).1.1.le ε hε
  have hc' : 0 ≤ ∑ T, C T := Finset.sum_nonneg fun T _ => (hc T).le
  refine ⟨(∑ T, C T) + 1, by positivity, ?_⟩
  intro H hH S
  let n := ⌊H⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hH)
  let A := fun T : F => {x ∈ (T.val : Set B.X) | GradingProjector.Cert V x n (V.data.a T.val - 2)}
  have ha : (⋃ T, A T).Finite := finite_iUnion fun T => (h T n hn).1
  have hj : InjOn f S := hi.mono fun _ hz => lossTwo_subset V hz.1
  have hs : f '' S ⊆ ⋃ T, A T := by
    rintro _ ⟨Z, ⟨hz, hb⟩, rfl⟩
    obtain ⟨hx, hZ⟩ := hf Z (lossTwo_subset V hz)
    obtain ⟨T, ht, hxt⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion.mpr ⟨⟨T, ht⟩, hxt, (cert V hZ.1).mono (Nat.le_floor hb) ?_⟩
    rw [(hd T ht).2]
    exact le_sub_iff_add_le.mpr hz.2
  refine ⟨(ha.subset hs).of_finite_image hj, ?_⟩
  have hb := (ncard_le_ncard hs ha).trans (ncard_iUnion_le_of_fintype A)
  rw [hj.ncard_image] at hb
  calc
    (S.ncard : ℝ) ≤ ∑ T, ((A T).ncard : ℝ) := by exact_mod_cast hb
    _ ≤ ∑ T, C T * (n : ℝ) ^ ε := Finset.sum_le_sum fun T _ => (h T n hn).2
    _ ≤ ((∑ T, C T) + 1) * H ^ ε := by
      rw [← Finset.sum_mul]
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hH)) hε.le)
        (by positivity) (by positivity)

/-- Intrinsic Hodge height gives the same exponent by polynomial
comparison with the clearing denominator. -/
theorem count_intrinsic (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {Z ∈ lossTwo (B := B) V | (V.intrinsicHeight Z : ℝ) ≤ H}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * H ^ ε := by
  obtain ⟨c, hc⟩ := lieDenominator_le_intrinsicHeight V
  let n := 9 * (r * r) + 1
  have hn : (0 : ℝ) < n := by unfold n; positivity
  let D : ℝ := c + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg _)
  let η := ε / n
  obtain ⟨C, hC, h⟩ := count_denominator V η (div_pos hε hn)
  refine ⟨C * D ^ η, by positivity, ?_⟩
  intro H hH S
  obtain ⟨hf, hb⟩ := h (D * H ^ n) (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hH))
  have hs : S ⊆ {Z ∈ lossTwo (B := B) V | (lieDenominator V Z : ℝ) ≤ D * H ^ n} := by
    rintro Z ⟨hz, ht⟩
    refine ⟨hz, ?_⟩
    calc
      _ ≤ (c : ℝ) * (V.intrinsicHeight Z : ℝ) ^ (9 * (r * r)) := by exact_mod_cast hc Z
      _ ≤ (c : ℝ) * H ^ (9 * (r * r)) := by gcongr
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (pow_le_pow_right₀ hH (Nat.le_succ _)) (by positivity) (by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    show (n : ℝ) * η = ε by unfold η; field_simp, ← mul_assoc] at hb
  exact ⟨hf.subset hs, (Nat.cast_le.mpr (ncard_le_ncard hs hf)).trans hb⟩

end
end ZilberPink.Coordinates.Slicing
