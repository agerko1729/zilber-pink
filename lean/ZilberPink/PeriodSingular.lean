import ZilberPink.DomainSlice
import ZilberPink.QuotientCurveAction
import ZilberPink.QuotientCurveRegular
import ZilberPink.QuotientRegularity
import ZilberPink.RamifiedClosure

/-!
# The period-image closure with finite stabilizers

The test uses invariant holomorphic functions on the quotient.
It agrees with the open slice test for torsion-free groups.
A lifted regular point of dimension zero or one descends to
a regular point even when the action is ramified.
-/

namespace ZilberPink.Coordinates

open Set ComplexGerms
open scoped Matrix.Norms.Elementwise

namespace PolarizedQuotient

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q}
    {A : Set (PolarizedQuotient w a Q Γ)}

theorem regularQuotient_of_slice_le_one
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) {k : ℕ} (hk : k ≤ 1)
    (hs : RegularAt (slicePreimage Γ C univ A) 1 k) : RegularQuotient A (mk Γ C) k := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact regularQuotient_zero_of_slice hQ hs
  · obtain ⟨φ, H, grp, fin, G, h₀, hc, hA, hv, he, hg⟩ := exists_curveAction hQ hI hs
    exact regularQuotient_of_curveAction G h₀ hc hA hv he hg

end PolarizedQuotient

namespace Variation

open PolarizedQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- Test the topological closure of the image, using holomorphic
functions on the quotient. Nontrivial stabilizers are permitted. -/
def periodSingular : Set (FlagQuotient V.label Γ) :=
  forget Γ '' {y ∈ closure (V.polarizedPeriodImage hΓ (whole X)) |
    ¬ ∃ k, RegularQuotient (closure (V.polarizedPeriodImage hΓ (whole X))) y k}

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
theorem periodSingular_eq_of_torsionFree (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1) :
    V.periodSingular hΓ = V.closureSingular hΓ := by
  simp only [periodSingular, closureSingular, regularQuotient_iff hQ hI hfree]

include hQ hI in
theorem regularQuotient_periodImage_closure_of_slice (C : polarizedFrames V.weight V.label (V.Q z))
    {k : ℕ} (hk : k ≤ 1)
    (h : RegularAt (flagSlice V.label (V.chosenImage hΓ (whole X)) C.val) 1 k) :
    RegularQuotient (closure (V.polarizedPeriodImage hΓ (whole X))) (PolarizedQuotient.mk Γ C) k := by
  apply regularQuotient_of_slice_le_one hQ hI hk
  apply regularAt_slicePreimage_closure hQ
  rwa [polarizedPeriodImage, V.slicePreimage_chosenPeriodMap hΓ hQ, inter_univ]

include hQ hI in
theorem periodSingular_preimage_empty_of_slices
    (h : ∀ C ∈ V.chosenImage hΓ (whole X), ∃ k ≤ 1,
      RegularAt (flagSlice V.label (V.chosenImage hΓ (whole X)) C) 1 k) :
    V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨y, ⟨_, hbad⟩, he⟩
  obtain ⟨C, rfl⟩ := Quotient.exists_rep y
  have hc : C.val ∈ V.chosenImage hΓ (whole X) :=
    ⟨⟨C.val, C.property.1⟩, ⟨x, mem_univ x, he.symm⟩, rfl⟩
  obtain ⟨k, hk, hreg⟩ := h _ hc
  exact hbad ⟨k, V.regularQuotient_periodImage_closure_of_slice hΓ hQ hI C hk hreg⟩

include hQ hI in
/-- Every smooth irreducible base in lattice rank at most three,
including groups with torsion and points of zero period dimension. -/
theorem periodConclusion_low_rank (hs : M.Smooth) (hr : r ≤ 3) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.periodSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.periodSingular hΓ) := by
  apply V.chosen_empty_of_tests hΓ hs _ (V.imageNumerical_empty_low_rank hs hr z)
  apply V.periodSingular_preimage_empty_of_slices hΓ hQ hI
  intro C hC
  have hp := (V.period_le_domain (whole X)).trans (V.domain_le_one_low_rank hr _)
  exact ⟨_, by omega, V.regularAt_slice_low_rank hΓ hQ hI hs hr hC⟩

include hQ hI in
theorem periodConclusion_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.periodSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.periodSingular hΓ) := by
  refine V.chosen_empty_of_tests hΓ hs ?_ (V.imageNumerical_empty_of_period_zero hs hp z)
  exact V.periodSingular_preimage_empty_of_slices hΓ hQ hI
    (fun _ hC => ⟨0, Nat.zero_le _, V.regularAt_slice_period_zero hΓ hQ hI hs hp hC⟩)

include hQ hI in
theorem periodConclusion_domain_le_one (hG : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hs : M.Smooth) (ha : V.data.a (whole X) ≤ 1) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.periodSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.periodSingular hΓ) := by
  by_cases hp : V.data.p (whole X) = 0
  · exact V.periodConclusion_period_zero hΓ hQ hI hs hp
  have hn : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  refine V.chosen_empty_of_tests hΓ hs ?_ (V.imageNumerical_empty_of_domain_le_one hs ha z)
  exact V.periodSingular_preimage_empty_of_slices hΓ hQ hI
    (fun _ hC => ⟨1, le_rfl, V.regularAt_slice_domain_le_one_pos hΓ hQ hG hs ha (by omega) hC⟩)

/-- For actual monodromy the group hypotheses are automatic. -/
theorem periodConclusion_monodromy_domain_le_one (z : X) (hs : M.Smooth) (ha : V.data.a (whole X) ≤ 1) :
    let hΓ : V.monodromyGroup z ≤ V.monodromyGroup z := le_rfl
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.periodSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.periodSingular hΓ) := by
  refine V.periodConclusion_domain_le_one (z := z) le_rfl ?_ ?_ (V.monodromy_maps_genericGroup z) hs ha
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_isometry γ
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_integral γ

end Variation
end ZilberPink.Coordinates