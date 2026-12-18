import ZilberPink.HodgeBasisHeight

/-!
# Point groups and integral Hodge vectors in a fixed marking

Inclusion of point groups reverses inclusion of integral Hodge vectors
in every padded tensor construction of fixed total weight. Conversely,
bounded tensor formats suffice to detect inclusion. Equality in the
same marking therefore identifies the least basis heights.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B C : Mat r}
    {Q P : Matrix (Fin r) (Fin r) ℚ}

/-- Smaller point groups have at least the same Hodge vectors. -/
theorem hodgeVectors_antitone (hB : Polarized w a Q B) (hC : Polarized w a P C)
    (h : pointGroup w a B ⊆ pointGroup w a C) (m k : ℕ) (p : ℤ) :
    hodgeVectors w a C m k p ⊆ hodgeVectors w a B m k p := by
  intro v hv
  refine ⟨hv.1, ?_, hv.2.2⟩
  by_cases hn : v = 0
  · simp [hn, Balanced]
  let G := {T : Mat r | T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho m k T).mulVec v = c • v}
  let D : LineDetector G := ⟨m, k, v, hv.1, hn, fun _ => Iff.rfl⟩
  refine D.balanced_of_torus hB ?_
  intro T hT
  obtain ⟨c, hc, he⟩ := common_scalar_of_hodgeVectors hC.basis (fun _ : Fin 1 => hv) T
    (h (torus_le_pointGroup w a B hT))
  exact ⟨torus_invertible w a B hB.basis hT, c, hc, he 0⟩

theorem hodgeVectors_eq_of_pointGroup_eq (hB : Polarized w a Q B) (hC : Polarized w a P C)
    (h : pointGroup w a B = pointGroup w a C) (m k : ℕ) (p : ℤ) :
    hodgeVectors w a B m k p = hodgeVectors w a C m k p :=
  Subset.antisymm (hodgeVectors_antitone hC hB h.ge m k p) (hodgeVectors_antitone hB hC h.le m k p)

theorem basisHeight_eq_of_pointGroup_eq (hB : Polarized w a Q B) (hC : Polarized w a P C)
    (h : pointGroup w a B = pointGroup w a C) (m k : ℕ) :
    basisHeight w a B m k = basisHeight w a C m k := by
  have he (H : ℕ) : HodgeBasisBound w a B m k H ↔ HodgeBasisBound w a C m k H := by
    simp only [HodgeBasisBound, hodgeVectors_eq_of_pointGroup_eq hB hC h]
  exact le_antisymm (basisHeight_le _ _ _ _ _ ((he _).mpr (basisHeight_spec ..)))
    (basisHeight_le _ _ _ _ _ ((he _).mp (basisHeight_spec ..)))

/-- Uniformly bounded tensor formats suffice to test this order relation. -/
theorem uniform_pointGroup_subset_iff_hodgeVectors (r b : ℕ) :
    ∃ m k : ℕ, ∀ (w : ℤ) (a : Fin r → ℤ), MatrixWords.characterDegree w a ≤ b →
      ∀ {B C : Mat r} {Q P : Matrix (Fin r) (Fin r) ℚ},
        Polarized w a Q B → Polarized w a P C →
        (pointGroup w a B ⊆ pointGroup w a C ↔
          ∀ j ≤ k, ∀ p, hodgeVectors w a C m j p ⊆ hodgeVectors w a B m j p) := by
  obtain ⟨m, k, hd⟩ := uniform_pointGroup_detector r b
  refine ⟨m, k, ?_⟩
  intro w a ha B C Q P hB hC
  refine ⟨fun h j _ p => hodgeVectors_antitone hB hC h m j p, ?_⟩
  intro h T hT
  obtain ⟨D, hm, hk⟩ := hd w a ha C hC.basis
  have ht := torus_le_pointGroup w a C
  obtain ⟨p, hp⟩ := D.exists_homogeneousWeight hC.basis ht
  have hh := h D.k hk p
  rw [← hm] at hh
  have hv := hh ⟨D.integral, D.balanced_of_torus hC ht, hp⟩
  obtain ⟨c, hc, he⟩ := common_scalar_of_hodgeVectors hB.basis (fun _ : Fin 1 => hv) T hT
  exact (D.detects T).mpr ⟨(rational_pointGroup _ _ _ hB.basis).det_ne hT, c, hc, he 0⟩

theorem pointGroup_subset_iff_hodgeVectors (hB : Polarized w a Q B) (hC : Polarized w a P C) :
    pointGroup w a B ⊆ pointGroup w a C ↔
      ∀ m k p, hodgeVectors w a C m k p ⊆ hodgeVectors w a B m k p := by
  refine ⟨hodgeVectors_antitone hB hC, ?_⟩
  intro h
  obtain ⟨m, k, he⟩ := uniform_pointGroup_subset_iff_hodgeVectors r (MatrixWords.characterDegree w a)
  exact (he w a le_rfl hB hC).mpr (fun j _ p => h m j p)

theorem HomogeneousWeight.mulVec {v : Word r m k → ℂ} (hv : HomogeneousWeight w p v)
    (T : Mat r) : HomogeneousWeight w p ((rho m k T).mulVec v) := by
  intro s hs
  by_contra he
  apply hs
  change (∑ t, rho m k T s t * v t) = 0
  apply Finset.sum_eq_zero
  intro t _
  by_contra ht
  apply he
  rw [degree_eq_of_rho_ne_zero (left_ne_zero_of_mul ht)]
  exact hv t (right_ne_zero_of_mul ht)

private theorem mapsTo_hodgeVectors (e : RationalChange r) (he : e.integral) :
    MapsTo (rho m k e.l).mulVec (hodgeVectors w a B m k p) (hodgeVectors w a (e.l * B) m k p) := by
  intro v hv
  refine ⟨hv.1.mulVec (rho_integral _ _ he.1), ?_, hv.2.2.mulVec e.l⟩
  intro s hs
  rw [Matrix.mulVec_mulVec, ← rho_mul, Matrix.mul_inv_rev, mul_assoc,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_left_inverse e.vl), mul_one]
  exact hv.2.1 s hs

/-- The tensor action of an integral change of marking transports the
entire set of integral Hodge vectors. -/
theorem image_hodgeVectors (e : RationalChange r) (he : e.integral) (w : ℤ) (a : Fin r → ℤ)
    (B : Mat r) (m k : ℕ) (p : ℤ) :
    (rho m k e.l).mulVec '' hodgeVectors w a B m k p = hodgeVectors w a (e.l * B) m k p := by
  refine Subset.antisymm (image_subset_iff.mpr (mapsTo_hodgeVectors e he)) ?_
  intro v hv
  have hh := mapsTo_hodgeVectors e.reverse ⟨he.2, he.1⟩ hv
  change (rho m k e.v).mulVec v ∈ hodgeVectors w a (e.v * (e.l * B)) m k p at hh
  rw [← mul_assoc, e.vl, one_mul] at hh
  refine ⟨_, hh, ?_⟩
  rw [Matrix.mulVec_mulVec, ← rho_mul, e.lv, rho_one, Matrix.one_mulVec]

end ZilberPink.Coordinates.Tensor
