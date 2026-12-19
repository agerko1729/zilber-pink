import ZilberPink.LegendreSlopes
import ZilberPink.ACLCombined
import ZilberPink.PeriodGeometry

/-!
# The finite-union target for two elliptic parameters
-/

namespace ZilberPink.Legendre.Parameter

open Set Coordinates AffineLine
noncomputable section

variable {P : Finset ℂ} (A B : Parameter (model P))

def simultaneous : Set (Space P) := {x | A.f x ∈ exceptional ∧ B.f x ∈ exceptional}

theorem rank_zero_pair (x : Space P) :
    (A.variation.directSum B.variation rfl).pointOrbitRank x = 0 ↔ x ∈ simultaneous A B := by
  rw [A.variation.directSum_zero_iff,rank_zero,rank_zero]
  rfl

variable (ha : (A.variation.directSum B.variation rfl).data.a (whole (Space P)) = 2)

include ha in
theorem numerical_locus_pair :
    locus (A.variation.directSum B.variation rfl).data.numerical = simultaneous A B := by
  let V := A.variation.directSum B.variation rfl
  rw [V.locus_numerical_curve (sdim_whole _).le (analyticCover _ (whole _))]
  ext x
  rw [mem_setOf_eq,← A.rank_zero_pair B x,ha]
  have hn : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
  change V.pointOrbitRank x + 2 ≤ 2 ↔ V.pointOrbitRank x = 0
  omega

variable (hp : (A.variation.directSum B.variation rfl).data.p (whole (Space P)) = 1)
    {z : Space P} {Γ : Subgroup (RationalChange 4)}
    (hΓ : (A.variation.directSum B.variation rfl).monodromyGroup z ≤ Γ)
    (hl : (A.variation.directSum B.variation rfl).DomainLevel (smooth _) z Γ)

include ha hp hl in
theorem finite_pair_iff :
    FiniteUnion ((A.variation.directSum B.variation rfl).atypicalByDimension hΓ) ↔ (simultaneous A B).Finite := by
  let V := A.variation.directSum B.variation rfl
  obtain ⟨_,hc,hn⟩ := V.domainGeometry (smooth _) hΓ hl
  have he : {x | V.pointOrbitRank x = 0} = simultaneous A B := Set.ext fun x => A.rank_zero_pair B x
  rw [V.atypicalByDimension_eq (smooth _) hΓ hl,V.finite_union_iff_conclusion_one (smooth _) hΓ hp hn,
    V.chosenConclusion_iff hΓ (smooth _),and_iff_left hn,
    V.imageConclusion_curve_iff_of_domain_two (sdim_whole _).le (analyticCover _ (whole _)) ha z hc,he]

end
end ZilberPink.Legendre.Parameter
