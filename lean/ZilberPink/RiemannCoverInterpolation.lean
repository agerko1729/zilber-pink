import ZilberPink.RiemannCoverCauchy
import ZilberPink.RiemannCoverIntegralDisk

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

theorem exists_interpolator (A : PlaneAtlas Ω) (x : Ω) :
    ∃ T : Distribution A, T.value x ≠ 0 ∧ ∀ y, A.proj y = A.proj x → y ≠ x → T.value y = 0 := by
  obtain ⟨b,hb⟩ := exists_selector A x
  have h := hb.self_of_nhds
  obtain ⟨T,hT⟩ := exists_distribution h
  have he (y : Ω) (hy : A.proj y = A.proj x) (c : ℂ) (he : b =ᶠ[𝓝 y] fun _ => c) :
      ∃ D : Spot A y, T.value y = c * ∫ z, D.test z ∂A.area := by
    have ha : y ∉ tsupport (kernel A b x) :=
      fun hh => h.away ⟨y,support_divide _ _ _ hh,hy⟩
    have hzero := notMem_tsupport_iff_eventuallyEq.mp ha
    obtain ⟨D,hD⟩ := Spot.exists_small (A := A) (he.and hzero)
    have h₁ (z : Ω) : b z * D.test z = c * D.test z := by
      by_cases hz : z ∈ D.set
      · exact congrArg (· * D.test z) (hD hz).1
      rw [D.test_zero (.inl hz),mul_zero,mul_zero]
    have h₂ (z : Ω) : kernel A b x z * D.bump z = 0 := by
      by_cases hz : z ∈ D.set
      · exact mul_eq_zero_of_left (hD hz).2 _
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun ht => hz (D.supported ht)))
    refine ⟨D,?_⟩
    rw [T.value_eq D.selector,hT hy D.selector]
    change (∫ z, b z * D.test z ∂A.area) + (∫ z, kernel A b x z * D.bump z ∂A.area) = _
    simp only [h₁,h₂,integral_zero,add_zero,integral_const_mul]
  refine ⟨T,?_,fun y hy hn => ?_⟩
  · obtain ⟨D,hD⟩ := he x rfl 1 h.one
    rw [hD,one_mul]
    exact D.integral_test_ne
  obtain ⟨D,hD⟩ := he y hy 0 (h.other y hy hn)
  rw [hD,zero_mul]

theorem Distribution.estimate (T : Distribution A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (D : Spot A x), D.radius ≤ 1 →
      ‖T.value x‖ * D.radius^2 ≤ C * (1+‖A.proj x‖)^2 := by
  obtain ⟨M,hM,hm⟩ := cut_bound
  have ht := T.nonneg
  refine ⟨T.constant * (1+Real.pi) * 2 * M,by positivity,fun x D hD => ?_⟩
  have hR : 1 ≤ 1+‖A.proj x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hz (y : Ω) (hy : y ∈ D.set) : ‖A.proj y‖ ≤ 1+‖A.proj x‖ := by
    linarith [D.dist_le hy,norm_sub_norm_le (A.proj y) (A.proj x)]
  have h := T.bound D.test_mem D.compact (subset_closure.trans D.supported_test)
    (show 0 ≤ 2 * (D.radius^2)⁻¹ * M by positivity) hR (fun y _ => D.test_bound hM hm y) hz
  have ha : A.area.real D.set ≤ Real.pi := by
    rw [D.area]
    exact mul_le_of_le_one_left Real.pi_pos.le (pow_le_one₀ D.pos.le hD)
  rw [T.value_eq D.selector]
  calc
    _ ≤ (T.constant * (1+‖A.proj x‖)^2 * (1+A.area.real D.set) * (2 * (D.radius^2)⁻¹ * M)) * D.radius^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = T.constant * (1+A.area.real D.set) * 2 * M * (1+‖A.proj x‖)^2 := by
      have := D.pos.ne'
      field_simp
    _ ≤ _ := by gcongr

end
end ZilberPink.RiemannCover
