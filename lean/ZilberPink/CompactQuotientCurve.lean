import ZilberPink.RecenterSlice
import ZilberPink.PeriodSingular

/-!
# Isolated irregular points of compact quotient images

Moving the center to a lifted flag changes the lowering
slice by multiplication by an invertible matrix. One-dimensional
regularity on the punctured slice therefore descends even when
stabilizers are present. Compactness gives a finite exceptional set.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set ComplexGerms
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q}
  {A : Set (PolarizedQuotient w a Q Γ)}

theorem biholomorphicAt_recenter {R : Mat r} (hR : R ∈ slicePreimage Γ C univ A) :
    BiholomorphicAt (slicePreimage Γ C univ A) R (slicePreimage Γ (lowerFrame C R) univ A) 1 := by
  obtain ⟨hD, _, hd, hl⟩ := lowerFrame_spec hR
  have hu := isUnit_iff_ne_zero.mpr hd
  have hC : (lowerFrame C R).val * R⁻¹ = C.val := by
    rw [hD, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
  let L := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ R⁻¹)
  let M := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ R)
  refine ⟨L, M, L.analyticAt R, M.analyticAt 1, Matrix.nonsing_inv_mul _ hu, mul_one R, ?_, ?_⟩
  · refine .of_forall fun T hT =>
      ⟨slicePreimage_mul (R.isUnit_nonsing_inv_det hu).ne_zero (LowerGauge.inv_lower hd hl) hC hT, ?_⟩
    change R * (R⁻¹ * T) = T
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]
  · refine .of_forall fun T hT => ⟨slicePreimage_mul hd hl hD.symm hT, ?_⟩
    change R⁻¹ * (R * T) = T
    rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
theorem regularQuotient_near_of_slice
    (h : ∀ᶠ R in 𝓝 1, R ∈ slicePreimage Γ C univ A → R ≠ 1 →
      RegularAt (slicePreimage Γ C univ A) R 1) :
    ∀ᶠ y in 𝓝 (mk Γ C), y ∈ A → y ≠ mk Γ C → RegularQuotient A y 1 := by
  let s := LowerGauge.sliceCoordinates a C.val
  have ht : Tendsto s (𝓝 C.val) (𝓝 1) := by
    rw [← LowerGauge.sliceCoordinates_self a C.property.1]
    exact (LowerGauge.analytic_sliceCoordinates a C.property.1).continuousAt
  have he := (eventually_relativeSlice (A := A) (C := C) hQ univ_mem).and
    ((ht.comp (continuous_subtype_val.tendsto C)).eventually h)
  filter_upwards [(isOpenQuotientMap Γ hQ).isOpenMap.image_mem_nhds he] with y hy hA hne
  obtain ⟨B, ⟨hm, hr⟩, rfl⟩ := hy
  obtain ⟨⟨hR, _⟩, hh⟩ := hm hA
  have hn : s B.val ≠ 1 := by
    intro he
    apply hne
    rw [← hh, show LowerGauge.sliceCoordinates a C.val B.val = 1 from he, lowerFrame_one]
  rw [← hh]
  exact regularQuotient_of_slice_le_one hQ hI le_rfl ((biholomorphicAt_recenter hR).regularAt (hr hR hn))

include hQ hI in
/-- Punctured regularity on each lifted slice leaves only finitely
many irregular points of the given compact subset. -/
theorem finite_irregular_of_slice (hA : IsCompact A)
    (h : ∀ C : polarizedFrames w a Q, mk Γ C ∈ A →
      ∀ᶠ R in 𝓝 1, R ∈ slicePreimage Γ C univ A → R ≠ 1 →
        RegularAt (slicePreimage Γ C univ A) R 1) :
    {x ∈ A | ¬ ∃ k, RegularQuotient A x k}.Finite := by
  classical
  let U := fun x => {y : PolarizedQuotient w a Q Γ | y ∈ A → y ≠ x → RegularQuotient A y 1}
  have hU (x) (hx : x ∈ A) : U x ∈ 𝓝 x := by
    obtain ⟨C, rfl⟩ := Quotient.exists_rep x
    exact regularQuotient_near_of_slice hQ hI (h C hx)
  obtain ⟨F, _, hF⟩ := hA.elim_nhds_subcover U hU
  apply F.finite_toSet.subset
  rintro y ⟨hy, hn⟩
  obtain ⟨x, hx, he⟩ := mem_iUnion₂.mp (hF hy)
  by_cases hxy : y = x
  · exact hxy.symm ▸ hx
  · exact (hn ⟨1, he hy hxy⟩).elim

end ZilberPink.Coordinates.PolarizedQuotient
