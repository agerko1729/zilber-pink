import ZilberPink.CorrespondencePointRelation
import ZilberPink.CorrespondencePointPivot
import ZilberPink.CorrespondenceRankMarked
import ZilberPink.UpperChartsOrbit

/-!
# Pointwise criterion for the joint orbit dimension of two elliptic periods
-/

namespace ZilberPink.Legendre

open Coordinates Coupled UpperCharts
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {A B : UpperCharts M} {x i j : X}

theorem match_of_equal_rank (hi : x ∈ A.patch i) (hj : x ∈ B.patch j)
    (hr : (A.variation.directSum B.variation rfl).pointOrbitRank x ≤ A.variation.pointOrbitRank x)
    (hb : B.variation.pointOrbitRank x ≠ 0) :
    ∃ e : RationalChange 2, Matches e.l (A.value i x) (B.value j x) := by
  let V := A.variation.directSum B.variation rfl
  have ha := A.pos x x (A.covers x)
  have hc := B.pos x x (B.covers x)
  have h := relations A B x hr hb
  obtain ⟨T,hT,ht⟩ := exists_hom (polarized ha).basis (polarized hc).basis h
  obtain ⟨e,he⟩ := rational_hom (V.markedGroup_rational (V.covers x)) hT ht
  have hm := match_of_hom ha hc h.grade he
  let u := A.variation.transition (A.covers x) hi
  let v := B.variation.transition hj (B.covers x)
  have h₁ : Matches u.l (A.value i x) (A.value x x) := A.mobius x i x (A.covers x) hi
  have h₂ : Matches v.l (B.value x x) (B.value j x) := B.mobius j x x hj (B.covers x)
  exact ⟨(v.comp e).comp u,(h₂.compose hm).compose h₁⟩

theorem pointRank_le_one_iff [IrreducibleSpace X] (hi : x ∈ A.patch i) (hj : x ∈ B.patch j) :
    (A.variation.directSum B.variation rfl).pointOrbitRank x ≤ 1 ↔
      QuadraticSlope (A.value i x) ∨ QuadraticSlope (B.value j x) ∨
      ∃ e : RationalChange 2, Matches e.l (A.value i x) (B.value j x) := by
  rw [← A.pointOrbitRank_zero_iff hi,← B.pointOrbitRank_zero_iff hj]
  constructor
  · intro h
    by_cases ha : A.variation.pointOrbitRank x = 0
    · exact Or.inl ha
    by_cases hb : B.variation.pointOrbitRank x = 0
    · exact Or.inr (Or.inl hb)
    have hn : 0 ≤ A.variation.pointOrbitRank x := Filtered.rank_nonneg _ _
    exact Or.inr (Or.inr (match_of_equal_rank hi hj (by omega) hb))
  letI := M.t1
  have hr := A.variation.directSum_domain_le B.variation rfl (point x)
  have ha := A.variation.domain_le_one_low_rank (by decide) (point x)
  have hb := B.variation.domain_le_one_low_rank (by decide) (point x)
  simp only [Variation.domain_point] at hr ha hb
  rintro (h | h | ⟨e,he⟩)
  · omega
  · omega
  exact he.pointRank_le hi hj

end
end ZilberPink.Legendre
