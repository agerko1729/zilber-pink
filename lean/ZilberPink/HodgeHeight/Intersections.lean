import ZilberPink.HodgeHeight.ExactRank

/-!
# Clearing the projector onto an intersection

Scale the complementary projectors to integral tests. Each test
commutes with the Weil operator. The sum of the squares has kernel
their common kernel in the polarized metric. Its coefficients can
be estimated in an orthonormal frame, uniformly in the fiber.
-/

namespace ZilberPink.Coordinates.GradingProjector
open Matrix EndHodge
noncomputable section
variable {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {S : Submodule ℂ (Vec r)}

private theorem star_adj (P : Projector Q S) :
    Q.map (algebraMap ℚ ℂ) * P.val = P.valᴴ * Q.map (algebraMap ℚ ℂ) := by
  have he : P.valᴴ = P.val.transpose := by
    ext i j
    obtain ⟨t, ht⟩ := rational_of_fixed (fun σ => congrFun (congrFun (P.rational σ) j) i)
    simp [conjTranspose_apply, ← ht]
  rw [he]
  exact P.adj

private theorem integral_complement (P : Mat r) (d : ℤ) (hi : FixedSpan.Integral ((d : ℂ) • P)) :
    ∃ A : Matrix (Fin r) (Fin r) ℤ, A.map (Int.castRingHom ℂ) = (d : ℂ) • (1 - P) := by
  choose T hT using fun i j => hi i j
  refine ⟨fun i j => (if i = j then d else 0) - T i j, ?_⟩
  ext i j
  change (((if i = j then d else 0) - T i j : ℤ) : ℂ) = _
  have he : (T i j : ℂ) = d * P i j := hT i j
  rw [Int.cast_sub, he]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, mul_sub]
  split <;> simp

private theorem complement_bound (P : Mat r) (d : ℤ) (N : ℕ)
    (hd : d.natAbs ≤ N) (hp : ∀ i j, ‖P i j‖ ≤ 1) (i j : Fin r) :
    ‖((d : ℂ) • (1 - P)) i j‖ ≤ (2 * N : ℕ) := by
  have h : ‖(1 : Mat r) i j‖ ≤ 1 := by rw [Matrix.one_apply]; split <;> simp
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  have he : ‖(1 - P) i j‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hp i j])
  exact (mul_le_mul (Nat.cast_le.mpr hd) he (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)

end
end ZilberPink.Coordinates.GradingProjector

namespace ZilberPink.Coordinates.GradingProjector
open Matrix EndHodge
noncomputable section
variable {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {S : Submodule ℂ (Vec r)}

/-- A rational Lie algebra containing the grading and its projector cost. -/
def BoundedLie (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r)
    (L : Submodule ℂ (Mat r)) (N : ℕ) : Prop :=
  RationalSpace L ∧ GradingLie.Closed L ∧ grade w a B ∈ L ∧
    ∃ (P : Projector (form Q) (subspace L)) (d : ℤ),
      d ≠ 0 ∧ d.natAbs ≤ N ∧ FixedSpan.Integral ((d : ℂ) • P.val)

theorem boundedLie_inf (r k : ℕ) :
    ∃ C e : ℕ, ∀ {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r},
      Polarized w a Q B → ∀ (L : Fin k → Submodule ℂ (Mat r)) (N : ℕ), 1 ≤ N →
      (∀ i, BoundedLie w a Q B (L i) N) → BoundedLie w a Q B (⨅ i, L i) (C * N ^ e) := by
  obtain ⟨C, hC⟩ := Intrinsic.polarized_denominator (r * r)
  refine ⟨C * (1 + k * (r * r) * 8)^(r * r), 3 * (r * r), ?_⟩
  intro w a Q B hB L N hn h
  let K := ⨅ i, L i
  have hr : RationalSpace K := fun σ X hX =>
    (Submodule.mem_iInf _).mpr (fun i => (h i).1 σ X ((Submodule.mem_iInf _).mp hX i))
  have hc : GradingLie.Closed K := fun X hX Y hY =>
    (Submodule.mem_iInf _).mpr (fun i =>
      (h i).2.1 X ((Submodule.mem_iInf _).mp hX i) Y ((Submodule.mem_iInf _).mp hY i))
  have hG : grade w a B ∈ K := (Submodule.mem_iInf _).mpr (fun i => (h i).2.2.1)
  obtain ⟨P, _⟩ := exists_projector_lie hB hr hc hG
  refine ⟨hr, hc, hG, P, ?_⟩
  choose A d hd hs hi using fun i => (h i).2.2.2
  let S := (form Q).map (algebraMap ℚ ℂ)
  let D := action (torusOperator w a B Complex.I)
  obtain ⟨T, ht, _, _, hm⟩ := Intrinsic.frame hB
  let U := action T
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  have hS : IsUnit S.det := (EndHodge.polarized hB).form_unit
  let F := fun i => (d i : ℂ) • (1 - (A i).val)
  let G := fun i => (d i : ℂ) • (1 - U * (A i).val * U⁻¹)
  have ha (i) := QuadraticLie.cert_normal hB (h i).1 (h i).2.1 (h i).2.2.1 (A i) ht hm
  have hf (i) : F i * D = D * F i := by
    have he : (A i).val * D = D * (A i).val := (ha i).1
    simp only [F, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, he]
  have hg (i) : G i * U = U * F i := by
    simp only [G, F, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one,
      nonsing_inv_mul_cancel_right _ _ hu]
  have hfp (i) : F i * P.val = 0 := by
    have he : (A i).val * P.val = P.val := by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      rw [← mulVec_mulVec]
      exact (A i).fixes _ ((Submodule.mem_iInf _).mp (P.lands v) i)
    simp [F, sub_mul, he]
  have hk (v) (hv : ∀ i, (F i).mulVec v = 0) : P.val.mulVec v = v := by
    apply P.fixes
    apply (Submodule.mem_iInf _).mpr
    intro i
    have he := hv i
    simp only [F, smul_mulVec, sub_mulVec, one_mulVec, smul_eq_zero, Int.cast_eq_zero, hd i,
      false_or, sub_eq_zero] at he
    rw [he]
    exact (A i).lands v

  choose M hM using fun i => integral_complement (A i).val (d i) (hi i)
  have hf' (i) : S⁻¹ * (F i)ᴴ * S = F i := by
    have e₀ : S * (A i).val = (A i).valᴴ * S := star_adj (A i)
    have e₁ : (F i)ᴴ * S = S * F i := by
      simp only [F, conjTranspose_smul, star_intCast, conjTranspose_sub, conjTranspose_one,
        smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, e₀]
    rw [mul_assoc, e₁, ← mul_assoc, nonsing_inv_mul _ hS, one_mul]
  let R := ∑ i, M i * M i
  have he : R.map (Int.castRingHom ℂ) = (1 : ℂ) • ∑ i, S⁻¹ * (F i)ᴴ * S * F i := by
    change (Int.castRingHom ℂ).mapMatrix (∑ i, M i * M i) = _
    simp only [map_sum, map_mul, one_smul, hf']
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun X => X * X) (hM i)
  have hh (i j l) : ‖G i j l‖ ≤ (2 * N : ℕ) :=
    complement_bound _ _ _ (hs i) (ha i).2 j l
  obtain ⟨b, hb, hl, Z, hZ⟩ := hC S D U P.val S D U F G hS hu hu hm hm hf hg (star_adj P)
    hfp hk 1 R one_ne_zero he (2 * N) (by rw [norm_one]; exact_mod_cast (show 1 ≤ 2 * N by omega)) hh
  refine ⟨b, hb, hl.trans ?_, fun i j => ⟨Z i j, congrFun (congrFun hZ i) j⟩⟩
  simp only [Fintype.card_fin]
  rw [mul_assoc C, pow_mul N, ← mul_pow]
  apply Nat.mul_le_mul_left
  refine Nat.pow_le_pow_left ?_ _
  calc
    _ ≤ N^3 + k * (r * r) * (2 * N)^3 := Nat.add_le_add_right (one_le_pow₀ hn) _
    _ = _ := by ring

end
end ZilberPink.Coordinates.GradingProjector

namespace ZilberPink.Coordinates.GradingProjector
open RationalAdvance
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- Several bounded projector conditions together suffice if every
direction they allow is a genuine point direction modulo the parabolic.
They need not recover the point algebra as a vector space. -/
theorem denominator_of_intersection (k : ℕ) :
    ∃ C e : ℕ, ∀ (x : B.X) (N : ℕ), 1 ≤ N → ∀ L : Fin k → Submodule ℂ (Mat r),
      (∀ i, BoundedLie V.weight V.label (V.Q x) (V.H x x) (L i) N) →
      (⨅ i, L i) ≤ V.pointLieSpace x ⊔ parabolicSpace V.label (V.H x x) →
      lieDenominator V (point x) ≤ C * N ^ e := by
  obtain ⟨M, a, hM⟩ := boundedLie_inf r k
  obtain ⟨D, b, hD⟩ := lieDenominator_of_exact_cert (M := B) V
  refine ⟨D * M ^ b, a * b, ?_⟩
  intro x N hn L h he
  let T := ⨅ i, L i
  let P := parabolicSpace V.label (V.H x x)
  have ht : Filtered.rank P T ≤ V.pointOrbitRank x := by
    have hm : T ⊔ P ≤ V.pointLieSpace x ⊔ P := sup_le he le_sup_right
    have := Submodule.finrank_mono hm
    have := Submodule.finrank_sup_add_finrank_inf_eq T P
    have := Submodule.finrank_sup_add_finrank_inf_eq (V.pointLieSpace x) P
    change Filtered.rank P T ≤ Filtered.rank P (V.pointLieSpace x)
    unfold Filtered.rank
    omega
  obtain ⟨hr, hc, hg, Q, hQ⟩ := hM (V.polarized x x (V.covers x)) L N hn h
  have hl : Cert V x (M * N ^ a) (V.pointOrbitRank x) := ⟨T, Q, hr, hc, hg, ht, hQ⟩
  have hx := V.group_of_max_orbit_smooth B.smooth (Y := point x) (Set.mem_singleton x) (V.domain_point x).symm
  exact (hD (Set.mem_singleton x) hx hl).trans_eq (by rw [mul_pow, pow_mul, mul_assoc])

end
end ZilberPink.Coordinates.GradingProjector
