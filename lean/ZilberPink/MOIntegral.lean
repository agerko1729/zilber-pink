import ZilberPink.DetectorTransport

/-!
# Integral transformations preserving a rational line

An integral matrix preserving the lattice in both directions
acts on a rational eigenline by a sign. Powers of a contracting
eigenvalue would give nonzero integral entries of norm less
than one. We use this on integral tensor line detectors.
-/

namespace ZilberPink.Coordinates.Tensor

variable {I : Type} [Fintype I] [DecidableEq I] {v : I → ℂ} {A B : Matrix I I ℂ} {c : ℂ}

omit [DecidableEq I] in
private theorem one_le_eigen_norm (hv : IntegralVec v) (hn : v ≠ 0) (hc : c ≠ 0)
    (hA : FixedSpan.Integral A) (he : A.mulVec v = c • v) : 1 ≤ ‖c‖ := by
  have hi (n : ℕ) : IntegralVec (c ^ n • v) := by
    induction n with
    | zero => simpa using hv
    | succ n ih => simpa only [pow_succ, Matrix.mulVec_smul, he, smul_smul] using ih.mulVec hA
  obtain ⟨i, hvi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  by_contra! h
  obtain ⟨n, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hvi)) h
  obtain ⟨a, ha⟩ := hi n i
  change (a : ℂ) = c ^ n * v i at ha
  have hne : a ≠ 0 := by
    intro he'
    rw [he', Int.cast_zero] at ha
    exact mul_ne_zero (pow_ne_zero n hc) hvi ha.symm
  have hu : 1 ≤ ‖(a : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show 1 ≤ |a| by have := abs_pos.mpr hne; omega)
  rw [ha, norm_mul, norm_pow] at hu
  exact hu.not_gt ((lt_div_iff₀ (norm_pos_iff.mpr hvi)).mp (by rwa [one_div]))

theorem eigen_sign (hv : IntegralVec v) (hn : v ≠ 0) (hc : c ≠ 0)
    (hA : FixedSpan.Integral A) (hB : FixedSpan.Integral B) (hi : B * A = 1)
    (he : A.mulVec v = c • v) : c = 1 ∨ c = -1 := by
  have he' : B.mulVec v = c⁻¹ • v := by
    calc
      _ = c⁻¹ • B.mulVec (c • v) := by rw [Matrix.mulVec_smul, inv_smul_smul₀ hc]
      _ = _ := by rw [← he, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  have ha := one_le_eigen_norm hv hn hc hA he
  have hb := one_le_eigen_norm hv hn (inv_ne_zero hc) hB he'
  rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr hc)] at hb
  have hd : ‖c‖ = 1 := le_antisymm hb ha
  obtain ⟨i, hvi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨u, hu⟩ := hv i
  obtain ⟨t, ht⟩ := hv.mulVec hA i
  rw [he] at ht
  change (t : ℂ) = c * v i at ht
  have h : ‖(t : ℂ)‖ = ‖(u : ℂ)‖ := by rw [ht, norm_mul, hd, one_mul, hu]
  rw [Complex.norm_intCast, Complex.norm_intCast] at h
  have heq : |t| = |u| := by exact_mod_cast h
  rcases abs_eq_abs.mp heq with heq | heq
  · left
    apply mul_right_cancel₀ hvi
    rw [← ht, heq, one_mul, hu]
  · right
    apply mul_right_cancel₀ hvi
    rw [← ht, heq, Int.cast_neg, hu, neg_one_mul]

theorem LineDetector.sign {r : ℕ} {G : Set (Mat r)} (D : LineDetector G)
    {e : RationalChange r} (hi : e.integral) (he : e.l ∈ G) :
    (rho D.m D.k e.l).mulVec D.v = D.v ∨ (rho D.m D.k e.l).mulVec D.v = -D.v := by
  obtain ⟨_, c, hc, hv⟩ := (D.detects _).mp he
  have hl : rho D.m D.k e.v * rho D.m D.k e.l = 1 := by rw [← rho_mul, e.vl, rho_one]
  rcases eigen_sign D.integral D.ne hc (rho_integral _ _ hi.1) (rho_integral _ _ hi.2) hl hv
    with rfl | rfl
  · exact Or.inl (hv.trans (one_smul _ _))
  · exact Or.inr (hv.trans (neg_one_smul _ _))

end ZilberPink.Coordinates.Tensor
