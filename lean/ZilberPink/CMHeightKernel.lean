import ZilberPink.LieHodgeHeight

/-!
# Bounded integral equations from the grading alone

As in HodgeKernel and LieHodgeHeight, the infinitesimal tensor
action gives linear equations over the integers. It suffices that
the generators belong to the point Lie algebra and that their
complex span contain the Hodge circle grading. The latter
condition alone forces any integral common eigenvector to be
balanced, by the circle flow.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r m k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ} {I : Type}

def GradeSpan (hB : Polarized w a Q B) (T : I → Matrix (Fin r) (Fin r) ℤ) : Prop :=
  (∀ i, (T i).map (Int.castRingHom ℂ) ∈ lieSpace (rational_pointGroup w a B hB.basis)) ∧
    grade w a B ∈ Submodule.span ℂ (range (fun i => (T i).map (Int.castRingHom ℂ)))

theorem balanced_of_grade_span (hB : Polarized w a Q B) (T : I → Mat r)
    (hs : grade w a B ∈ Submodule.span ℂ (range T)) {u : Word r m k → ℂ} (hi : IntegralVec u)
    (hu : ∀ i, ∃ c : ℂ, ∀ j, HasDerivAt
      (fun t => (rho m k (expFlow (T i) t)).mulVec u j) (c * u j) 0) :
    Balanced w a B u := by
  by_cases hn : u = 0
  · simp [hn, Balanced]
  let G := {S : Mat r | S.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho m k S).mulVec u = c • u}
  have hG : RationalGroup G := by
    simpa only [forall_const] using rational_common_scalar (fun _ : Fin 1 => u) (fun _ => hi)
  let D : LineDetector G := ⟨m, k, u, hi, hn, fun _ => Iff.rfl⟩
  have hl : Submodule.span ℂ (range T) ≤ lieSpace hG := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (D.mem_lieSpace_iff hG _).mpr (hu i)
  apply (circle_fixed_iff w a hB.basis u).mp
  let A := fun t => rho m k (torusOperator w a B t)
  refine circle_fixes_line A u ?_ ?_ ?_ ?_ hn hi.real ?_
  · simp only [A, torusOperator_one w a B hB.basis, rho_one]
  · intro t v _ _ _ _
    simp only [A, torusOperator_mul w a B hB.basis, rho_mul]
  · intro i j
    apply (rho_torusOperator_continuousOn _ _ w a B i j).mono
    exact fun t ht => (norm_one_iff_star_inv t).mpr ht
  · exact fun t _ _ => rho_real _ _ (torusOperator_conj hB t)
  intro t ht ht'
  have he : Complex.exp ((t.arg : ℂ) * Complex.I) = t := by
    have hh := (norm_one_iff_star_inv t).mpr ⟨ht, ht'⟩
    simpa only [hh, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I t
  have hv : (fun i j => deriv (fun x => torusFlow w a B Complex.I x i j) 0) ∈ lie G := by
    rw [torusFlow_deriv_I]
    exact smul_mem_lie Complex.I (hl hs)
  have h := hG.mem_of_flow (torusFlow_zero w a B hB.basis Complex.I)
    (torusFlow_add w a B hB.basis Complex.I)
    (fun i j => (torusFlow_analyticAt w a B Complex.I 0 i j).differentiableAt) hv t.arg
  rw [torusFlow, he] at h
  obtain ⟨_, c, _, hc⟩ := h
  exact ⟨c, hc⟩

theorem exists_integral_grade_kernel (hB : Polarized w a Q B) (m k : ℕ) (p : ℤ)
    (T : I → Matrix (Fin r) (Fin r) ℤ)
    (hs : GradeSpan hB T)
    {H : ℝ} (hH : 0 ≤ H) (hT : ∀ i s t, ‖(T i s t : ℂ)‖ ≤ H) :
    ∃ (J : Type) (M : Matrix J (Word r m k) ℤ),
      (∀ s t, ‖(M s t : ℂ)‖ ≤ 1 + hodgeMatrixFactor r m k * H) ∧
      ∀ u, u ∈ hodgeVectors w a B m k p ↔ IntegralVec u ∧ u ∈ IntegerKernel.kernel M := by
  classical
  let W := Word r m k
  by_cases he : ∃ v ∈ hodgeVectors w a B m k p, v ≠ 0
  swap
  · push Not at he
    refine ⟨W, 1, ?_, fun u => ?_⟩
    · intro s t
      apply le_trans (b := 1) _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hH))
      by_cases h : s = t <;> simp [Matrix.one_apply, h]
    · change _ ↔ IntegralVec u ∧ ((1 : Matrix W W ℤ).map (Int.castRingHom ℂ)).mulVec u = 0
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      refine ⟨fun h => ⟨h.1, he u h⟩, ?_⟩
      rintro ⟨hi, rfl⟩
      exact ⟨hi, by simp [Balanced], by simp [HomogeneousWeight]⟩
  obtain ⟨v, hv, hn⟩ := he
  let F : ℝ := (r * r * (k * m) : ℕ) * H
  choose A hA hd using fun i => exists_integral_tensor_derivative m k (T i) (hT i)
  have hX (i) : (T i).map (Int.castRingHom ℂ) ∈ lieSpace (rational_pointGroup w a B hB.basis) :=
    hs.1 i
  choose c hc using fun i => common_eigenvalue_of_hodgeVectors hB.basis hv hn (hX i) (hd i)
  have hi (i : I) : (∃ z : ℤ, (z : ℂ) = c i) ∧ ‖c i‖ ≤ Fintype.card W * F :=
    integral_eigenvalue_bound (M := (A i).map (Int.castRingHom ℂ))
      (fun s t => ⟨A i s t, rfl⟩) (hA i) hv.1 hn (hc i v hv)
  choose b hb using fun i => (hi i).1
  have hb' (i) : ‖(b i : ℂ)‖ ≤ Fintype.card W * F := by rw [hb]; exact (hi i).2
  have hF : 0 ≤ F := mul_nonneg (Nat.cast_nonneg _) hH
  obtain ⟨M, hM, hm⟩ := joint_kernel (fun s : W => w * degree s ≠ p) A b hF
    (mul_nonneg (Nat.cast_nonneg _) hF) hA hb'
  refine ⟨_, M, fun s t => (hM s t).trans_eq ?_, fun u => ?_⟩
  · simp only [hodgeMatrixFactor, Nat.cast_mul, Nat.cast_add, Nat.cast_one, F, W]
    ring
  · rw [hm]
    constructor
    · intro hu
      refine ⟨hu.1, fun s hh => ?_, fun i => ?_⟩
      · by_contra hz
        exact hh (hu.2.2 s hz)
      · rw [hb]
        exact hc i u hu
    · rintro ⟨hu, hw, he⟩
      refine ⟨hu, balanced_of_grade_span hB _ hs.2 hu ?_, fun s hh => ?_⟩
      · intro i
        refine ⟨b i, fun j => ?_⟩
        have ht := hd i u j
        rw [he i] at ht
        exact ht
      · by_contra hz
        exact hh (hw s hz)

private theorem basisBound_of_grade_span (hB : Polarized w a Q B) (m k : ℕ) (p : ℤ)
    (T : I → Matrix (Fin r) (Fin r) ℤ)
    (hs : GradeSpan hB T)
    {H : ℝ} (hH : 0 ≤ H) (hT : ∀ i s t, ‖(T i s t : ℂ)‖ ≤ H)
    {L : ℕ} (hL : ((1 + 2 * Fintype.card (Word r m k)) * (1 + (1 + hodgeMatrixFactor r m k * H))) ^
      (3 ^ Fintype.card (Word r m k) : ℕ) ≤ (L : ℝ)) :
    BasisBound (hodgeVectors w a B m k p) L := by
  obtain ⟨J, A, hA, he⟩ := exists_integral_grade_kernel hB m k p T hs hH hT
  obtain ⟨b, v, hv, hh⟩ := IntegerKernel.bounded_basis A (1 + hodgeMatrixFactor r m k * H)
    (by positivity) (by simpa only [Complex.norm_intCast] using hA)
  let K := IntegerKernel.kernel A
  refine ⟨_, K.subtype ∘ b, b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective),
    fun i => ?_, fun i s => ?_, fun u hu => ?_⟩
  · exact (he _).mpr ⟨fun j => ⟨v i j, (hv i j).symm⟩, (b i).property⟩
  · change ‖(b i).val s‖ ≤ _
    rw [hv, Complex.norm_intCast]
    exact (hh i s).trans hL
  · rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    exact ((he _).mp hu).2

/-- A single bound for every total weight and every tensor level
up to `k`. The integral family may have redundant generators. -/
theorem uniform_basisHeight_of_grade_span (r m k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
        (hB : Polarized w a Q B) {I : Type} (T : I → Matrix (Fin r) (Fin r) ℤ),
        GradeSpan hB T →
        ∀ H : ℝ, 0 ≤ H → (∀ i s t, ‖(T i s t : ℂ)‖ ≤ H) →
          (basisHeight w a B m k : ℝ) ≤ C * (1 + H) ^ N := by
  let D := Fintype.card (Word r m k)
  let M : ℝ := hodgeMatrixFactor r m k
  let C : ℝ := (1 + 2 * D) * (2 + M)
  let N := 3 ^ D
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (by linarith)
  refine ⟨2 + C ^ N, N, by positivity, ?_⟩
  intro w a B Q hB I T hs H hH hT
  have h1 : 1 ≤ 1 + H := le_add_of_nonneg_right hH
  let R := (C * (1 + H)) ^ N
  have hR : 0 ≤ R := by unfold R; positivity
  let L := 2 + ⌊R⌋₊
  have hL : R ≤ (L : ℝ) := by
    simp only [L, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.lt_floor_add_one R]
  have hbound : HodgeBasisBound w a B m k L := by
    refine ⟨Nat.le_add_right _ _, fun j hj p => ?_⟩
    apply basisBound_of_grade_span hB m j p T hs hH hT
    have hd : Fintype.card (Word r m j) ≤ D := by
      simp only [D,card_word]
      exact Nat.pow_le_pow_right (by positivity) hj
    have hm : (hodgeMatrixFactor r m j : ℝ) ≤ M := Nat.cast_le.mpr (hodgeMatrixFactor_mono hj)
    have ha : 1 + 2 * (Fintype.card (Word r m j) : ℝ) ≤ 1 + 2 * (D : ℝ) := by gcongr
    have hb : 1 + (1 + hodgeMatrixFactor r m j * H) ≤ (2 + M) * (1 + H) := by
      nlinarith only [mul_le_mul_of_nonneg_right hm hH, hH, hM]
    refine le_trans ?_ hL
    apply le_trans _ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC h1)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hd))
    apply pow_le_pow_left₀ (by positivity)
    rw [show C * (1 + H) = (1 + 2 * D) * ((2 + M) * (1 + H)) by unfold C; ring]
    exact mul_le_mul ha hb (by positivity) (by positivity)
  calc
    _ ≤ (L : ℝ) := Nat.cast_le.mpr (basisHeight_le w a B m k hbound)
    _ ≤ 2 + R := by
      simp only [L, Nat.cast_add, Nat.cast_ofNat]
      exact add_le_add le_rfl (Nat.floor_le hR)
    _ ≤ _ := by
      rw [add_mul, show R = C ^ N * (1 + H) ^ N from mul_pow ..]
      exact add_le_add (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 2) (one_le_pow₀ h1)) le_rfl

end ZilberPink.Coordinates.Tensor
