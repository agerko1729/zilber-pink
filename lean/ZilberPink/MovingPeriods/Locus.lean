import ZilberPink.FiniteOpenComponents
import ZilberPink.Isolation.Projections
import ZilberPink.MovingPeriods.Density
import ZilberPink.MovingPeriods.Regularity

/-!
# Singular periods and small defect

The component of a closed preimage of period values has
strictly smaller period dimension than every strict enlargement.
Consequently a component of period defect at most that of the
base is either special or contained in a numerical exception.
-/

namespace ZilberPink.Coordinates.Variation
open Set
open private OrbitLoss.atypical_families from ZilberPink.Isolation.Projections
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r}
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
local notation "D" => V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
local notation "E" => whole B.X

/-- The generic fiber dimension cannot decrease on passing to a component
of a closed preimage of period values. This includes singular components. -/
theorem fiber_le_component_of_period {S : Set (FlagQuotient V.label Γ)}
    (hs : IsClosed (V.chosenPeriodMap hg ⁻¹' S)) {Y Z : Subvariety B.X}
    (hy : Y ∈ maximalMembers (inside (V.chosenPeriodMap hg ⁻¹' S))) (hle : Y ≤ Z) :
    sdim Z - V.data.p Z ≤ sdim Y - V.data.p Y := by
  obtain ⟨U,hu,hn,hU⟩ := ProjectiveModel.RegularInCharts.component_patch hs hy
  obtain ⟨G,hg',hn',hG⟩ := V.exists_relative_open_fiber_bound Y
  obtain ⟨x,hx,hxu,hxg⟩ := Y.isIrreducible.2 _ _ hu hg' hn hn'
  obtain ⟨W,hw,hxw,h₀,hd⟩ := V.exists_large_contracted (hle hx)
  have ht : (W : Set B.X) ⊆ V.chosenPeriodMap hg ⁻¹' S := by
    intro y hY
    change V.chosenPeriodMap hg y ∈ S
    rw [V.chosenPeriodMap_constant_on hg B.smooth h₀ hY hxw]
    exact hy.1 hx
  have he : W ≤ Y := by
    by_contra he
    obtain ⟨y,hy',hyu,hny⟩ := W.isIrreducible.2 _ _ hu Y.isClosed.isOpen_compl ⟨x,hxw,hxu⟩
      (not_subset.mp he)
    exact hny (hU ⟨ht hy',hyu⟩)
  have hh := hG W he ⟨x,hxw,hxg⟩
  omega

theorem MovingRigidity.numerical (hr : MovingRigidity (B:=B) V)
    (hd : V.restrictedMonodromyRank E ≤ V.data.p E + 1) : FiniteLocus V.data.numerical := by
  apply finiteLocus_of_finite_max B.smooth.1
  refine (hr.period_optima hd).subset fun Z hz => ⟨subset_univ _,fun W _ hs => ?_⟩
  have hb := V.data_bounds B.smooth
  obtain ⟨C,hc,hle,he⟩ := Data.exists_special hb W
  have ha := hb.domain_eq hle he.symm
  have hu := hb.period_mono hle
  have ht : V.data.δ E ≤ V.data.δ C :=
    le_of_not_gt fun hv => hz.2 C ⟨hc,hv⟩ (hs.trans_le hle)
  exact hz.1.2.trans_le (ht.trans (sub_le_sub ha.ge hu))

include hl hp in
/-- A singular component of defect at most that of the base is
covered by one atypical member. Components of larger defect
may instead be treated by flatness or by finiteness of source optima. -/
theorem bku_of_singular_defect (hn : FiniteLocus V.data.numerical)
    (hs : ∀ Y ∈ maximalMembers (inside D), V.data.δ Y ≤ V.data.δ E ∨
      V.data.p Y = 0 ∨ (optima V.data.e (inside (Y : Set B.X))).Finite) :
    FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ univ := by
  letI := B.M.noetherian
  have hD := (V.domainGeometry B.smooth hg hl).2.1
  let A := V.data.atypical (inside D)
  let F (Y : Subvariety B.X) := {Z ∈ maximalMembers A | Z ≤ Y ∧ Z ∈ V.data.special}
  have hb := V.data_bounds B.smooth
  have ht (Y : Subvariety B.X) (hy : Y ∈ maximalMembers (inside D)) : (F Y).Finite := by
    rcases hs Y hy with hd | h₀ | ho
    · obtain ⟨C,hc,hle,he⟩ := Data.exists_special hb Y
      have hC : C ∈ A := by
        rcases hle.eq_or_lt with rfl|hlt
        · exact .inr ⟨hc,hy.1⟩
        have hdim := sdim_strictMono B.smooth.1 hlt
        have hm := fiber_le_component_of_period hg hD hy hle
        have ha := hb.domain_eq hle he.symm
        refine .inl ⟨hc,lt_of_lt_of_le ?_ hd⟩
        unfold Data.δ
        omega
      exact (finite_singleton C).subset fun Z hZ =>
        (hZ.2.1.trans hle).eq_or_lt.resolve_right (hZ.1.2 C hC)
    · refine (finite_singleton Y).subset fun Z hZ => hZ.2.1.eq_or_lt.resolve_right fun hlt => ?_
      exact hZ.2.2 Y hlt (V.group_eq_of_period_zero_smooth B.smooth h₀ hlt.le).symm
    apply ho.subset
    rintro Z ⟨hz,hzy,hsp⟩
    exact Data.inside_maximal_optimal hb _ ⟨⟨hsp,hzy⟩,fun W hw hlt =>
      hz.2 W (.inr ⟨hw.1,fun _ hx => hy.1 (hw.2 hx)⟩) hlt⟩
  constructor
  · rw [OrbitLoss.atypical_families hg hl hp]
    apply finiteLocus_of_finite_max B.smooth.1
    refine (hn.1.union ((finite_maximalMembers_inside hD).biUnion ht)).subset fun Z hz => ?_
    rcases hz.1 with he | ⟨he,hZD⟩
    · exact .inl ⟨he,fun W hw hlt => hz.2 W (.inl hw) hlt⟩
    obtain ⟨Y,hy,hle⟩ := exists_maximal_inside hD hZD
    exact .inr (mem_iUnion₂.mpr ⟨Y,hy,hz,hle,he⟩)
  rw [BKU.atypical_eq V hg B.smooth hl hp]
  exact V.atypicalBySheaf_ne_univ (B:=B) hg hl

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation
open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} (h : MovingRigidity (B:=B) V)
local notation "E" => whole B.X
include h

theorem MovingRigidity.source_optima {Y : Subvariety B.X}
    (hd : V.restrictedMonodromyRank Y ≤ V.data.p Y + 1) (hp : V.data.p Y ≤ 2) :
    (optima V.data.e (inside (Y : Set B.X))).Finite :=
  (LocalHodgeRepresentation.refl V).finite_optima_of_defect_eq rfl hp (h.period_optima hd)

theorem MovingRigidity.bku {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (hd : V.restrictedMonodromyRank E ≤ V.data.p E+1)
    (hs : ∀ Y ∈ maximalMembers (inside (V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg)),
      V.data.δ Y ≤ V.data.δ E ∨ V.data.p Y = 0 ∨
      V.restrictedMonodromyRank Y ≤ V.data.p Y + 1 ∧ V.data.p Y ≤ 2) :
    FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ univ := by
  refine bku_of_singular_defect hg hl hp (h.numerical hd) fun Y hy => ?_
  rcases hs Y hy with ht|ht|⟨ht,hu⟩
  · exact .inl ht
  · exact .inr (.inl ht)
  exact .inr (.inr (h.source_optima ht hu))

end
end ZilberPink.Coordinates.Variation

/-!
## The full singularity test at connected neat level

Full moving period dimension gives the empty family for every
variation. With moving codimension one, elliptic comparison
gives numerical finiteness. For the singularity clause there
is an additional, explicit test on the singular components.
-/

namespace ZilberPink.Coordinates.BKU
open Set DomainQuotient
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hi : Γ ≤ V.integralIdentityGroup B.smooth z)
    (hn : NeatLevel Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
local notation "E" => whole B.X

include hi hn hp in
theorem moving_near_full (h : V.MovingRigidity (B:=B)) (hd : V.restrictedMonodromyRank E ≤ V.data.p E + 1)
    (hs : ∀ Y ∈ maximalMembers (inside (V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg)),
      V.data.δ Y ≤ V.data.a E - V.restrictedMonodromyRank E + 1 ∨ V.data.p Y = 0 ∨
      V.restrictedMonodromyRank Y ≤ V.data.p Y + 1 ∧ V.data.p Y ≤ 2) :
    (maximalMembers (atypical V hg)).Finite ∧ ZilberPink.locus (atypical V hg) ≠ univ := by
  have hl := integral_level (B:=B) V hi
  have hm : V.data.p E ≤ V.restrictedMonodromyRank E := (V.restrictedMonodromyRank_bounds E).1
  rcases hm.eq_or_lt with he|he
  · rw [atypical_empty_of_full_moving V hg hi hn hp he]
    refine ⟨finite_empty.subset (fun _ h => h.1),?_⟩
    simpa [ZilberPink.locus] using (empty_ne_univ : (∅ : Set B.X) ≠ univ)
  have ht : V.data.a E - V.restrictedMonodromyRank E + 1 = V.data.δ E := by unfold Data.δ;omega
  rw [ht] at hs
  obtain ⟨h₁,h₂⟩ := h.bku hg hl hp hd hs
  exact ⟨h₁.1,h₂⟩

end
end ZilberPink.Coordinates.BKU
