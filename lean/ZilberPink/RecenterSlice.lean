import ZilberPink.SeparatedSlice

/-!
# Recentering a relative slice

Products and inverses of lowering unipotent matrices are
lowering unipotent. Multiplication thus gives an exact linear
change of ambient coordinates between these two slices.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {C D : polarizedFrames w a Q}
  {A : Set (PolarizedQuotient w a Q Γ)} {U : Set (Mat r)} {R T : Mat r}

private theorem mul_lower
    (hR : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (hT : ∀ i j, a j ≤ a i → T i j = (1 : Mat r) i j) :
    ∀ i j, a j ≤ a i → (R * T) i j = (1 : Mat r) i j := by
  intro i j hij
  suffices h : (R * T) i j = ((1 : Mat r) * 1) i j by simpa only [one_mul] using h
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hik : a k ≤ a i
  · rw [hR i k hik]
    by_cases h : i = k
    · subst k
      rw [hT i j hij]
    · simp only [Matrix.one_apply_ne h, zero_mul]
  · have hk : k ≠ j := fun he => hik (he.symm ▸ hij)
    rw [hT k j (hij.trans (le_of_not_ge hik)), Matrix.one_apply_ne hk, mul_zero, mul_zero]

theorem slicePreimage_mul (hd : R.det ≠ 0)
    (hl : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j) (he : C.val * R = D.val)
    (ht : T ∈ slicePreimage Γ D univ A) : R * T ∈ slicePreimage Γ C univ A := by
  obtain ⟨B, hB, rfl⟩ := ht
  have he' : C.val * (R * B.val) = D.val * B.val := by rw [← mul_assoc, he]
  let F : sliceDomain C univ := ⟨R * B.val,
    ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hd B.property.1.1,
      mul_lower hl B.property.1.2.1, he'.symm ▸ B.property.1.2.2⟩, mem_univ _⟩
  have hh : sliceClass Γ C univ F = sliceClass Γ D univ B := congrArg (mk Γ) (Subtype.ext he')
  exact ⟨F, show sliceClass Γ C univ F ∈ A by rwa [hh], rfl⟩

theorem exists_centered_retraction (ho : IsOpen U) (hR : R ∈ relativeSlice C A U)
    {g : Mat r → Mat r} (hg : AnalyticAt ℂ g R)
    (he : ∀ᶠ T in 𝓝 R, g T ∈ relativeSlice C A U ∧ (T ∈ relativeSlice C A U → g T = T)) :
    ∃ D : polarizedFrames w a Q, D.val ∈ U ∧ mk Γ D ∈ A ∧
      ∃ f : Mat r → Mat r, AnalyticAt ℂ f 1 ∧ ∀ᶠ T in 𝓝 1,
        f T ∈ slicePreimage Γ D univ A ∧ (T ∈ slicePreimage Γ D univ A → f T = T) := by
  let D := lowerFrame C R
  obtain ⟨hD, hA, hd, hl⟩ := lowerFrame_spec hR.1
  have hU : D.val ∈ U := hD.symm ▸ hR.2
  have hu := isUnit_iff_ne_zero.mpr hd
  have hC : D.val * R⁻¹ = C.val := by rw [hD, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
  let L := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ R)
  let M := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ R⁻¹)
  have h₀ : L 1 = R := mul_one _
  have ht : Tendsto L (𝓝 1) (𝓝 R) := by rw [← h₀]; exact L.continuous.tendsto 1
  have hm : ∀ᶠ T : Mat r in 𝓝 R, C.val * T ∈ U :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (ho.mem_nhds hR.2)
  refine ⟨D, hU, hA, M ∘ (g ∘ L), (M.analyticAt _).comp (hg.comp_of_eq (L.analyticAt 1) h₀), ?_⟩
  filter_upwards [ht.eventually he, ht.eventually hm] with T ht hm
  constructor
  · exact slicePreimage_mul (R.isUnit_nonsing_inv_det hu).ne_zero (LowerGauge.inv_lower hd hl) hC ht.1.1
  · intro hT
    have hh : L T ∈ relativeSlice C A U := ⟨slicePreimage_mul hd hl hD.symm hT, hm⟩
    change R⁻¹ * g (L T) = T
    rw [ht.2 hh, show L T = R * T from rfl, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]

end ZilberPink.Coordinates.PolarizedQuotient
