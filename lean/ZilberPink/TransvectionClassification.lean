import ZilberPink.TransvectionProportional
import ZilberPink.TransvectionExamples

/-!
# The exact numerical alternative for any two affine elliptic parameters
-/

namespace ZilberPink.Legendre

open Set Coordinates AffineLine
noncomputable section

namespace Parameter

variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}
    (ha : a ≠ 0) (hA : ∀ x, A.f x = a * coord x + b)
    (hc : c ≠ 0) (hB : ∀ x, B.f x = c * coord x + d)
    {z : Space P} {Γ : Subgroup (RationalChange 4)}
    (hΓ : (A.variation.directSum B.variation rfl).monodromyGroup z ≤ Γ)
    (hl : (A.variation.directSum B.variation rfl).DomainLevel (smooth _) z Γ)
include ha hA hc hB hl

theorem atypical_empty_of_same_branches (he : branches a b = branches c d) :
    (A.variation.directSum B.variation rfl).atypicalByDimension hΓ = ∅ := by
  let V := A.variation.directSum B.variation rfl
  have hd := domain_of_same_branches ha hA hc hB he
  rw [V.atypicalByDimension_eq (smooth _) hΓ hl]
  exact (V.domainConclusion_of_small (smooth _) hΓ hl (Or.inr (Or.inr hd.le))).2.1

/-- For any domain level, the finite-union assertion for this pair is
equivalent to an alternative concerning only the parameters. -/
theorem finite_affine_pair_iff :
    FiniteUnion ((A.variation.directSum B.variation rfl).atypicalByDimension hΓ) ↔
      branches a b = branches c d ∨ (simultaneous A B).Finite := by
  by_cases he : branches a b = branches c d
  · rw [atypical_empty_of_same_branches ha hA hc hB hΓ hl he]
    exact iff_of_true ⟨∅,Subset.rfl,finite_empty,rfl⟩ (Or.inl he)
  obtain ⟨_,hp,hd⟩ := ranks_of_distinct_branches ha hA hc hB he z
  rw [or_iff_right he,A.finite_pair_iff B hd hp hΓ hl]

end Parameter

namespace Dilation

variable {c : ℂ} (h : c ≠ 0)
    {z : Space (poles c)} {Γ : Subgroup (RationalChange 4)}
    (hΓ : (system h).monodromyGroup z ≤ Γ) (hl : (system h).DomainLevel (smooth _) z Γ)
include hl

theorem atypical_empty_iff :
    (system h).atypicalByDimension hΓ = ∅ ↔ c = 1 ∨ c = -1 := by
  constructor
  · intro hn
    by_contra! he
    have hx := center_atypical h he.1 he.2 hΓ hl
    rw [hn] at hx
    exact hx
  intro he
  have hL (x : Space (poles c)) : (left c).f x = 1*coord x + 0 := by simp [left_f]
  have hR (x : Space (poles c)) : (right h).f x = c*coord x + (1-c)/2 := by
    change 1/2+c*(coord x-1/2) = _
    ring
  apply Parameter.atypical_empty_of_same_branches one_ne_zero hL h hR hΓ hl
  apply (Parameter.branches_eq_iff one_ne_zero h).mpr
  rcases he with h₁ | h₂
  · exact Or.inl ⟨h₁,by rw [h₁]; norm_num⟩
  exact Or.inr ⟨h₂,by rw [h₂]; norm_num⟩

end Dilation
end
end ZilberPink.Legendre
