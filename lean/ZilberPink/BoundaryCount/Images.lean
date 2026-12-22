import ZilberPink.BoundaryCount.Conclusion
import ZilberPink.BKUImages
import ZilberPink.ADFFiniteness
import ZilberPink.SmoothCurves

/-!
# Counting all atypical subvarieties on a curve

The dimension inequality detects orbit loss of at least two.
The other clause in the definition of atypicality contributes
only a fixed finite set of additional subvarieties. This clause
uses the actual period image at the indicated level.

The period map must be proper. DomainLevel suffices and is
implied by ArithmeticLevel. No neatness hypothesis is used.
-/

namespace ZilberPink.Coordinates.BKU

open Set DomainQuotient RationalAdvance
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) {z : A.X}
    {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel A.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg A.smooth))
    (hd : sdim (whole A.X) ≤ 1)

include hl hp hd in
/-- All but finitely many atypical members are loss-two points. -/
theorem finite_exceptions_curve :
    (atypical V hg \ (ZilberPink.point '' {x | V.highOrbitLoss x})).Finite := by
  letI := A.M.noetherian
  have hr := (V.period_le_sdim _).trans hd
  have hf := finite_inside_curve A.smooth.1 hd
    (V.isClosed_hodgeSingular_preimage_one A.smooth hg hl hr)
    (V.singular_proper_of_period_le_one A.smooth hg hl hr)
  refine hf.subset ?_
  rw [atypical_eq V hg A.smooth hl hp, V.atypicalBySheaf_eq, V.atypicalByDimension_eq A.smooth hg hl,
    Variation.chosenCombined, V.chosenImageNumerical_eq]
  rintro Y ⟨h|⟨_, h⟩, hn⟩
  · obtain ⟨x, he, hx⟩ := (V.imageNumerical_curve_iff_smooth A.smooth hd z).mp h
    exact (hn ⟨x, by simpa only [Variation.highOrbitLoss, V.domain_point] using hx,
      SetLike.coe_injective he.symm⟩).elim
  exact image_subset_iff.mp h

include hl hp hd in
private theorem count_of_points (D : Subvariety A.X → ℕ) (ε : ℝ) (hε : 0 < ε)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let T := {x | V.highOrbitLoss x ∧ (D (ZilberPink.point x) : ℝ) ≤ H}
      T.Finite ∧ (T.ncard : ℝ) ≤ C * H^ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {Y ∈ atypical V hg | (D Y : ℝ) ≤ H}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * H^ε := by
  let E := atypical V hg \ (ZilberPink.point '' {x | V.highOrbitLoss x})
  have hE : E.Finite := finite_exceptions_curve V hg hl hp hd
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C + E.ncard, by positivity, fun H hH => ?_⟩
  intro S
  let T := {x | V.highOrbitLoss x ∧ (D (ZilberPink.point x) : ℝ) ≤ H}
  obtain ⟨hT, ht⟩ := hc H hH
  have hs : S ⊆ ZilberPink.point '' T ∪ E := by
    rintro Y ⟨hy, hY⟩
    by_cases he : Y ∈ ZilberPink.point '' {x | V.highOrbitLoss x}
    · obtain ⟨x, hx, rfl⟩ := he
      exact .inl ⟨x, ⟨hx, hY⟩, rfl⟩
    exact .inr ⟨hy, he⟩
  have hf := (hT.image ZilberPink.point).union hE
  have hn : S.ncard ≤ T.ncard + E.ncard :=
    (ncard_le_ncard hs hf).trans ((ncard_union_le ..).trans (Nat.add_le_add_right (ncard_image_le hT) _))
  refine ⟨hf.subset hs, (Nat.cast_le.mpr hn).trans ?_⟩
  rw [Nat.cast_add, add_mul]
  exact add_le_add ht (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hH hε.le))

include hl hp hd in
/-- Global subpower count by the denominator of the full Lie projector. -/
theorem count_atypical_denominator (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {Y ∈ atypical V hg | (lieDenominator V Y : ℝ) ≤ H}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * H^ε :=
  count_of_points V hg hl hp hd _ ε hε (V.count_loss hd ε hε)

include hl hp hd in
/-- Global subpower count by the intrinsic tensor height. -/
theorem count_atypical_intrinsic (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {Y ∈ atypical V hg | (V.intrinsicHeight Y : ℝ) ≤ H}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * H^ε :=
  count_of_points V hg hl hp hd _ ε hε (V.count_intrinsic hd ε hε)

end
end ZilberPink.Coordinates.BKU
