import ZilberPink.HodgeBasisHeight
import ZilberPink.MetricCompact

/-!
# Finiteness of point groups at bounded Hodge basis height

In a fixed marking there are finitely many integral detector
vectors of bounded entries and prescribed tensor exponents.
Their line stabilizers determine the possible groups.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r : ℕ}

noncomputable def basisFormats (r b : ℕ) : ℕ × ℕ :=
  let h := uniform_pointGroup_detector r b
  (h.choose, h.choose_spec.choose)

/-- Choose formats containing an actual detecting line before stacking
a spanning family. The stack can use three times as many factors. -/
theorem exists_detector_in_basisFormats {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    (hB : B.det ≠ 0) :
    let t := basisFormats r (MatrixWords.characterDegree w a)
    ∃ D : LineDetector (pointGroup w a B), D.m = t.1 ∧ D.k ≤ t.2 :=
  (uniform_pointGroup_detector r _).choose_spec.choose_spec w a le_rfl B hB

/-- The finite list of tensor spaces used for the basis height
depends only on the rank and Hodge indices. -/
noncomputable def pointBasisHeight (w : ℤ) (a : Fin r → ℤ) (B : Mat r) : ℕ :=
  let t := basisFormats r (MatrixWords.characterDegree w a)
  basisHeight w a B t.1 t.2

theorem detector_of_pointBasisHeight {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} (h : Polarized w a Q B) :
    let t := basisFormats r (MatrixWords.characterDegree w a)
    ∃ D : LineDetector (pointGroup w a B), D.m = t.1 ∧ D.k ≤ 3 * t.2 ∧
      ∀ s, ‖D.v s‖ ≤ pointBasisHeight w a B := by
  intro t
  obtain ⟨D, hm, hk⟩ := exists_detector_in_basisFormats (w := w) (a := a) h.basis
  have hb := (basisHeight_spec w a B t.1 t.2).2 D.k hk
  obtain ⟨d, hm', hk', hd⟩ := D.exists_small_of_basisBound h (H := pointBasisHeight w a B)
    (by rw [hm]; exact hb)
  exact ⟨d, hm'.trans hm, by change D.k ≤ t.2 at hk; omega, hd⟩

private def stabilizer (m k : ℕ) (v : Word r m k → ℂ) : Set (Mat r) :=
  {T | T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho m k T).mulVec v = c • v}

theorem finite_groups_of_detector_bound (r m k H : ℕ) :
    {G : Set (Mat r) | ∃ D : LineDetector G, D.m = m ∧ D.k ≤ k ∧ ∀ s, ‖D.v s‖ ≤ H}.Finite := by
  let U := fun i j => stabilizer (r := r) i j '' {v | IntegralVec v ∧ ‖v‖ ≤ H}
  have hf : (⋃ j ∈ Iic k, U m j).Finite :=
    (finite_Iic k).biUnion fun j _ => (MetricCompact.finite_integral_norm_le (I := Word r m j) H).image _
  apply hf.subset
  rintro G ⟨D, hm, hk, hv⟩
  have hU : G ∈ U D.m D.k :=
    ⟨D.v, ⟨D.integral, (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr hv⟩,
      Set.ext fun T => (D.detects T).symm⟩
  rw [hm] at hU
  exact mem_iUnion₂.mpr ⟨D.k, hk, hU⟩

theorem finite_pointGroups_of_basisHeight (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℕ) :
    {G | ∃ B, Polarized w a Q B ∧ pointBasisHeight w a B ≤ H ∧ pointGroup w a B = G}.Finite := by
  let t := basisFormats r (MatrixWords.characterDegree w a)
  apply (finite_groups_of_detector_bound r t.1 (3 * t.2) H).subset
  rintro _ ⟨B, hB, hH, rfl⟩
  obtain ⟨D, hm, hk, hv⟩ := detector_of_pointBasisHeight hB
  exact ⟨D, hm, hk, fun s => (hv s).trans (Nat.cast_le.mpr hH)⟩

end ZilberPink.Coordinates.Tensor
