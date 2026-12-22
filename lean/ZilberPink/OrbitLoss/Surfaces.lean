import ZilberPink.RationalCurves.Ternary
import ZilberPink.OrbitLoss.Defect

/-!
# Atypical loci on period surfaces with a represented curve

There are two tests at a proper level. Whole-base optima control the
strict defect drops. On the singular preimage we treat components
contracted by the represented system by their orbit spread, and components with smaller orbit
dimension by the represented curve. A component with full orbit
dimension must be contracted by the represented system.
-/

namespace ZilberPink.Coordinates.BKU

open Set WeightedVariation
noncomputable section

variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {U : Variation B.M s}
    {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))

include hl in
/-- Finiteness refers to singular period values, regardless of the
dimension of their preimages. -/
theorem period_zero_of_finite_singular (hs : (V.hodgeSingular hg).Finite)
    {Y : Subvariety B.X} (hY : (Y : Set B.X) ⊆ V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg) :
    V.data.p Y = 0 := by
  letI := V.t2Space_domain B.smooth hg hl
  let S := V.hodgePeriodMap hg B.smooth '' (B.M.value ⁻¹' (Y : Set B.X))
  have hc : IsPreconnected S := (B.M.isPreconnected_subvariety Y).image _
    (V.continuous_hodgePeriodMap hg B.smooth).continuousOn
  let f : DomainQuotient Γ (V.hodgeDomain z) → FlagQuotient V.label Γ :=
    PolarizedQuotient.forget Γ ∘ Subtype.val
  have hi : Function.Injective f := (PolarizedQuotient.forget_injective Γ).comp Subtype.val_injective
  have hf : S.Finite := by
    refine (hs.preimage hi.injOn).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    change PolarizedQuotient.forget Γ (V.polarizedPeriodMap hg x) ∈ V.hodgeSingular hg
    rw [V.forget_polarizedPeriodMap]
    exact hY hx
  apply V.period_eq_zero_of_chosenPeriodMap_constant hg
  intro x hx y hy
  apply (V.hodgePeriodMap_eq_iff B.smooth hg x y).mp
  by_contra hn
  exact hc.infinite_of_nontrivial ⟨_, ⟨B.M.point x, hx, rfl⟩, _, ⟨B.M.point y, hy, rfl⟩, hn⟩ hf

private theorem finite_numerical
    (hf : (optima V.data.e (inside (whole B.X : Set B.X))).Finite) :
    FiniteLocus V.data.numerical := by
  have he : inside (whole B.X : Set B.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  exact finiteLocus_of_finite_max B.smooth.1 _
    ((he ▸ hf).subset (Data.numerical_maximal_optimal (V.data_bounds B.smooth)))

include hl hp in
/-- If every component of the inverse image of the singular
locus is contracted, only whole-base optima are needed. This includes a smooth period image. -/
theorem of_whole_optima
    (hf : (optima V.data.e (inside (whole B.X : Set B.X))).Finite)
    (hs : ∀ Y ∈ maximalMembers (inside (V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg)),
      V.data.p Y = 0) :
    FiniteLocus (atypical V hg) ∧ ZilberPink.locus (atypical V hg) ≠ univ := by
  have ha := V.domainGeometry B.smooth hg hl
  have hd := (V.conclusion_iff_numerical_of_flat_components B.smooth ha.2.1 hs).mpr
    (finite_numerical (B := B) hf)
  rw [atypical_eq V hg B.smooth hl hp, V.atypicalBySheaf_eq, V.atypicalByDimension_eq B.smooth hg hl]
  exact ((V.chosenConclusion_iff hg B.smooth).mpr
    ⟨(V.imageLocusConclusion_iff_smooth B.smooth z _).mpr hd, ha.2.2⟩).2

include hl hp in
/-- In period dimension at most two with finitely many singular
values, equality of period defects and finiteness of the represented
system's whole-base period optima suffice. -/
theorem of_period_defect (h : V.LocalHodgeRepresentation U)
    (he : U.data.δ (whole B.X) = V.data.δ (whole B.X)) (hv : V.data.p (whole B.X) ≤ 2)
    (hf : (optima U.data.δ (inside (whole B.X : Set B.X))).Finite)
    (hs : (V.hodgeSingular hg).Finite) :
    FiniteLocus (atypical V hg) ∧ ZilberPink.locus (atypical V hg) ≠ univ :=
  of_whole_optima (B := B) hg hl hp (h.finite_optima_of_defect_eq (B := B) he hv hf)
    (fun _ hY => period_zero_of_finite_singular (B := B) hg hl hs hY.1)

include hl hp in
/-- The only extra geometric test concerns singular components with
full generic orbit dimension. They must be contracted by U.
Whole-base period optima for U suffice. -/
theorem represented_period_surface (h : V.LocalHodgeRepresentation U)
    (hu : U.data.p (whole B.X) ≤ 1) (hv : V.data.p (whole B.X) = 2)
    (ha : V.data.a (whole B.X) ≤ U.data.a (whole B.X) + 1)
    (hf : (optima U.data.δ (inside (whole B.X : Set B.X))).Finite)
    (hs : ∀ Y ∈ maximalMembers (inside (V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg)),
      V.data.a Y = V.data.a (whole B.X) → U.data.p Y = 0) :
    FiniteLocus (atypical V hg) ∧ ZilberPink.locus (atypical V hg) ≠ univ := by
  have he := h.period_defect_le (B := B) (whole B.X)
  unfold Data.δ at he
  have hu' : U.data.p (whole B.X) = 1 := by omega
  have hd : U.data.δ (whole B.X) = V.data.δ (whole B.X) := by unfold Data.δ; omega
  have ht := h.finite_optima_of_defect_eq (B := B) hd hv.le hf
  have hh := (Variation.LocalHodgeRepresentation.refl U).finite_optima_of_defect_eq
    (B := B) rfl (by omega) hf
  have hU := U.finiteOptima_of_finite_numerical_one B.smooth hu' (finite_numerical (B := B) hh)
  let A := V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
  obtain ⟨hc, hA, hn⟩ := V.domainGeometry B.smooth hg hl
  have hfin : FiniteWith V.data.e (fun _ => True) A := by
    letI := B.M.noetherian
    apply FiniteWith.of_components hA
    intro Y hY
    refine ⟨?_, fun _ _ => trivial⟩
    by_cases hy : U.data.p Y = 0
    · have hspread : V.OrbitSpreadLE (Y : Set B.X) 1 := by
        apply (V.orbitSpreadLE_iff Y).mpr
        intro x hx
        have hx' : point x ≤ Y := singleton_subset_iff.mpr hx
        have hi := h.increment B.smooth (le_whole Y)
        have hj := h.orbit_le (point x)
        have hk := U.domain_eq_smooth B.smooth hx' (U.group_eq_of_period_zero_smooth B.smooth hy hx')
        rw [V.domain_point] at hj
        omega
      exact V.finite_optima_of_componentOrbitSpread hspread.components Y.isClosed
    have hlt := V.period_lt_of_chosen_preimage hg B.smooth hA hn hY.1
    have hle := h.period_le B.smooth Y
    have hpos : 0 ≤ U.data.p Y := Int.natCast_nonneg _
    have huY : U.data.p Y = U.data.p (whole B.X) := by omega
    have heY : U.data.δ Y = V.data.δ Y := by
      have h₁ := U.domain_eq_smooth B.smooth (le_whole Y) (U.group_eq_of_full_period B.smooth huY)
      have h₂ := V.domain_mono (le_whole Y)
      have h₃ := h.orbit_le Y
      have h₄ : V.data.a Y ≠ V.data.a (whole B.X) := fun e => hy (hs Y hY e)
      unfold Data.δ
      omega
    exact h.finite_optima_of_defect_eq (B := B) heY (by omega)
      ((hU _ Y.isClosed).subset (CodimensionTest.period_optima_subset (A := B) U _))
  have hw : inside (whole B.X : Set B.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  rw [atypical_eq V hg B.smooth hl hp, V.atypicalBySheaf_eq, V.atypicalByDimension_eq B.smooth hg hl]
  exact (V.chosenConclusion_of_finite_optima hg B.smooth hc hn (hw ▸ ht) hfin.1).2

/-- Extend a list of period dimension at most one on a unirational
base. Moving summands of the selected list have rank at most two.
There is no rank condition on the added or stationary summands. -/
theorem rank_two_sublist_surface {w : ℤ} {d : ℕ} {p : PrimeChart.Pol d} {hn : p ≠ 0}
    {φ : (AffinePrincipal.obj p hn).X → B.X}
    (hφ : (AffinePrincipal.obj p hn).M.RegularInCharts B.M φ) (hd : DenseRange φ)
    (L K : List (WeightedVariation B.M w)) (hK : K ⊆ L)
    (hr : ∀ T ∈ K, 0 < T.V.data.p (whole B.X) → T.r ≤ 2)
    (hu : (sum K).V.data.p (whole B.X) ≤ 1) (hv : (sum L).V.data.p (whole B.X) = 2)
    (ha : (sum L).V.data.a (whole B.X) ≤ (sum K).V.data.a (whole B.X) + 1)
    {Γ : Subgroup (RationalChange (sum L).r)} (hg : (sum L).V.monodromyGroup z ≤ Γ)
    (hl : (sum L).V.DomainLevel B.smooth z Γ) (hp : IsProperMap ((sum L).V.hodgePeriodMap hg B.smooth))
    (hs : ∀ Y ∈ maximalMembers (inside ((sum L).V.chosenPeriodMap hg ⁻¹' (sum L).V.hodgeSingular hg)),
      (sum L).V.data.a Y = (sum L).V.data.a (whole B.X) → (sum K).V.data.p Y = 0) :
    FiniteLocus (atypical (sum L).V hg) ∧ ZilberPink.locus (atypical (sum L).V hg) ≠ univ := by
  apply represented_period_surface (B := B) hg hl hp
    (representation_sum K fun _ ht => (quotient_of_mem (hK ht)).representation) hu hv ha _ hs
  have ht := Legendre.ModularDescent.rank_two_unirational hφ hd K hr hu
  exact (((sum K).V.pullbackZilberPink_iff (A := B)).mp ht _ (whole B.X).isClosed).subset
    (CodimensionTest.period_optima_subset (A := B) (sum K).V _)

end
end ZilberPink.Coordinates.BKU

/-!
## Projector bounds from a split ternary sublist
-/

namespace ZilberPink.Coordinates

open Set WeightedVariation
noncomputable section
namespace PairProjector

open AffinePrincipal Fuchsian.SpinSquare

variable {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    (L K : List (WeightedVariation (obj p hp).M 0)) (hK : K ⊆ L)
    (hS : ∀ T ∈ K, 0 < T.V.data.p (whole (obj p hp).X) → SplitTernary (S := obj p hp) T)
    (hd : (sum K).V.data.p (whole (obj p hp).X) ≤ 1) (Y : Subvariety (obj p hp).X)

include hS hd in
private theorem ternary_period_optima :
    (optima (sum K).V.data.δ (inside (Y : Set (obj p hp).X))).Finite := by
  let S := obj p hp
  have hf := ternary_period_curve (S := S) (hp := hp) S.M.regular_id Function.surjective_id.denseRange K
    (Classical.arbitrary S.X) (fun T ht hm => .inl (hS T ht hm)) hd
  exact (((sum K).V.pullbackZilberPink_iff (A := S)).mp hf _ Y.isClosed).subset
    (CodimensionTest.period_optima_subset (A := S) (sum K).V _)

include hK hS hd

/-- On a principal open of any dimension only the selected factors need
to satisfy the ternary period-curve criterion. -/
theorem ternary_defect_locus :
    Bound (B := obj p hp) L Y (locus {Z | Z ≤ Y ∧ (sum L).V.data.δ Z < (sum K).V.data.δ Y}) :=
  bound_of_period_defect (B := obj p hp) L
    (representation_sum K fun _ ht => (quotient_of_mem (hK ht)).representation) Y
    (ternary_period_optima K hS hd Y)

/-- The full complex point bound holds when the extra orbit dimensions
fit in the generic period fiber of the selected sublist on Y. -/
theorem split_ternary_sublist
    (hr : (sum L).V.data.a Y - (sum K).V.data.a Y ≤ sdim Y - (sum K).V.data.p Y) :
    Bound (B := obj p hp) L Y (PointExcess.drops False (sum L).V Y 1) := by
  apply (ternary_defect_locus L K hK hS hd Y).excess_of_defect
  rw [Variation.source_defect_sdim, Data.δ]
  omega

/-- Finiteness of all source optima on the specified input when the
selected sublist accounts for its period defect in period dimension
at most two. The remaining factors are unrestricted. -/
theorem finite_optima_of_ternary_sublist
    (he : (sum K).V.data.δ Y = (sum L).V.data.δ Y) (hq : (sum L).V.data.p Y ≤ 2) :
    (optima (sum L).V.data.e (inside (Y : Set (obj p hp).X))).Finite := by
  have hr : (sum L).V.LocalHodgeRepresentation (sum K).V :=
    representation_sum K fun _ ht => (quotient_of_mem (hK ht)).representation
  exact hr.finite_optima_of_defect_eq (B := obj p hp) he hq (ternary_period_optima K hS hd Y)

end PairProjector

end
end ZilberPink.Coordinates
