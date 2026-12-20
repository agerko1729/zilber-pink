import ZilberPink.BKUMain
import ZilberPink.BKUSpecialClosure

/-!
# Membership in the atypical family through the smallest projected Hodge subdomain
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

variable (B : ModelObj) {r : ℕ} (V : Variation B.M r) {z : B.X}
  {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
  (hi : Γ ≤ V.integralIdentityGroup B.smooth z)
  (hf : Γ.relIndex (V.integralGenericGroup B.smooth z) ≠ 0)
  (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))

include hi hf hp

/-- The test uses the entire subvariety image and allows singular inputs. -/
theorem mem_atypical_iff (Y : Subvariety B.X) :
    Y ∈ atypical V hg ↔
      Y ∈ maximalMembers (inside ((V.hodgePeriodMap hg B.smooth ∘ B.M.point) ⁻¹' V.specialPeriodClosure hg Y)) ∧
      (V.data.a (whole B.X) - V.data.a Y > V.data.p (whole B.X) - V.data.p Y ∨
        ∀ t ∈ V.domainPeriodImage hg (V.hodgeDomain z) Y,
          ¬ ∃ k, Regular (V.domainPeriodImage hg (V.hodgeDomain z) (whole B.X)) t k) := by
  have hl := (V.arithmeticLevel_of_connected B.smooth z hi hf).domain
  rw [atypical_eq V hg B.smooth hl hp,V.atypicalBySheaf_eq]
  simp only [Variation.atypicalByDimension,mem_setOf_eq,V.pathSpecial_iff_component_specialPeriodClosure hg B.smooth hi,
    (V.isClosed_domainPeriodImage_of_proper B.smooth hg hp (whole B.X)).closure_eq,
    V.geometricDefect_iff B.smooth hg hl]
  refine and_congr_right fun _ => or_congr ?_ Iff.rfl
  simp only [Data.δ]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    omega
  intro h
  exact ⟨_,_,rfl,rfl,by omega⟩

theorem closed_iff_maximal :
    IsClosed (locus (atypical V hg)) ↔ (maximalMembers (atypical V hg)).Finite := by
  have hl := (V.arithmeticLevel_of_connected B.smooth z hi hf).domain
  rw [atypical_eq V hg B.smooth hl hp]
  exact (closed_locus_iff_finite B (V.countable_atypicalBySheaf (B:=B) hg hl)).trans
    (finiteUnion_iff_maximal B.smooth.1)

end
end ZilberPink.Coordinates.BKU
