import ZilberPink.RiemannCoverInterpolation
import ZilberPink.RiemannCoverRadius

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

open PathCover

variable [T2Space Ω] {P : Finset ℂ} {π : Ω → punctured P} (hc : IsCoveringMap π) (x : Ω)

/-- A holomorphic function of uniformly bounded growth interpolates the delta function
at one point of a fiber. The covering can have infinitely many sheets. -/
theorem separator_bound :
    ∃ (f : Ω → ℂ) (C : ℝ),
      (∀ y, AnalyticAt ℂ (f ∘ ((PlaneAtlas.ofCovering (isOpen_punctured P) hc).chart y).lift) (π y).val) ∧
      (∀ y, ‖f y‖ ≤ C * (1 + ‖(π y).val‖)^(2 + P.card * 2)) ∧
      f x = 1 ∧ ∀ y, π y = π x → y ≠ x → f y = 0 := by
  borelize Ω
  let A := PlaneAtlas.ofCovering (isOpen_punctured P) hc
  obtain ⟨T,hT,h₀⟩ := exists_interpolator A x
  obtain ⟨C,hC,he⟩ := T.estimate
  let g : Ω → ℂ := fun y => T.value y * (zeros P (A.proj y))^2
  have hg : g x ≠ 0 := mul_ne_zero hT (pow_ne_zero _ (zeros_ne (π x).property))
  let C' := C * (4 * (size P)^P.card)^2
  have hb (y : Ω) : ‖g y‖ ≤ C' * (1 + ‖A.proj y‖)^(2 + P.card * 2) := by
    obtain ⟨D,hD⟩ := exists_spot hc y
    have hr := he y D (hD.trans_le (radius_incl (π y).property).1)
    let R := 1 + ‖A.proj y‖
    let B := 4 * (size P * R)^P.card
    have hs := one_le_size P
    have hn : 0 < B := by unfold B R; positivity
    rw [hD] at hr
    change ‖T.value y‖ * (‖zeros P (A.proj y)‖ / B)^2 ≤ C * R^2 at hr
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hn)] at hr
    change ‖T.value y * (zeros P (A.proj y))^2‖ ≤ C' * R^(2 + P.card*2)
    rw [norm_mul,norm_pow]
    refine hr.trans_eq ?_
    unfold B C'
    rw [mul_pow (size P),pow_add,pow_mul]
    ring
  refine ⟨fun y => g y / g x,C' / ‖g x‖,?_,?_,div_self hg,?_⟩
  · intro y
    have hz : AnalyticAt ℂ (A.proj ∘ (A.chart y).lift) (A.proj y) :=
      analyticAt_id.congr (proj_germ A y).symm
    have ha := (analytic_zeros P _).comp hz
    exact ((T.analytic y).mul (ha.pow 2)).div_const
  · intro y
    change ‖g y / g x‖ ≤ C' / ‖g x‖ * (1 + ‖A.proj y‖)^(2 + P.card*2)
    rw [norm_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hb y) (norm_nonneg _)
  intro y hy hn
  have h : T.value y = 0 := h₀ y (congrArg Subtype.val hy) hn
  simp [g,h]

theorem exists_separator :
    ∃ (f : Ω → ℂ) (C : ℝ) (N : ℕ),
      (∀ y, AnalyticAt ℂ (f ∘ ((PlaneAtlas.ofCovering (isOpen_punctured P) hc).chart y).lift) (π y).val) ∧
      (∀ y, ‖f y‖ ≤ C * (1 + ‖(π y).val‖)^N) ∧
      f x = 1 ∧ ∀ y, π y = π x → y ≠ x → f y = 0 := by
  obtain ⟨f,C,h⟩ := separator_bound hc x
  exact ⟨f,C,_,h⟩

end
end ZilberPink.RiemannCover
