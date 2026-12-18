import ZilberPink.CompactPeriodSingular
import ZilberPink.ConstantPeriodImage
import ZilberPink.NumericalPeriodOne

/-!
# Finiteness at period dimension one

Each numerical member maps to one exceptional period. Over
any such period with algebraic fiber, every special member
is a component of the fiber. On a compact smooth base the
combined conclusion is therefore equivalent to finiteness
of the exceptional periods, in arbitrary lattice rank.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- All special members in a closed period fiber are components.
There is no restriction on the ambient period dimension. -/
theorem special_in_chosen_fiber (hs : M.Smooth) {b : FlagQuotient V.label Γ}
    (hc : IsClosed (V.chosenPeriodMap hΓ ⁻¹' {b})) :
    V.data.special ∩ inside (V.chosenPeriodMap hΓ ⁻¹' {b}) ⊆
      maximalMembers (inside (V.chosenPeriodMap hΓ ⁻¹' {b})) := by
  apply V.special_in_flat_components hs hc
  intro Y hY
  exact V.period_eq_zero_of_chosenPeriodMap_constant hΓ fun _ hx _ hy =>
    (mem_singleton_iff.mp (hY.1 hx)).trans (mem_singleton_iff.mp (hY.1 hy)).symm

/-- Only the individual fibers at exceptional periods need to
be Zariski closed for the numerical equivalence. -/
theorem finite_numerical_iff_exceptional_periods (hs : M.Smooth) (hp : V.data.p (whole X) = 1)
    (hc : ∀ x : X, V.pointOrbitRank x + 2 ≤ V.data.a (whole X) →
      IsClosed (V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x})) :
    FiniteLocus (V.chosenImageNumerical hΓ) ↔
      (V.chosenPeriodMap hΓ '' {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}).Finite := by
  letI := M.noetherian
  rw [V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth hs, ← V.locus_numerical_period_one hs hp]
  constructor
  · intro h
    have hm := h.1
    rw [V.maximal_numerical_period_one hs hp] at hm
    simp only [locus, image_iUnion]
    refine hm.biUnion fun Z hZ => ?_
    obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
    refine (finite_singleton (V.chosenPeriodMap hΓ x)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact V.chosenPeriodMap_constant_on hΓ hs (V.period_zero_of_numerical_period_one hs hp hZ) hy hx
  · intro h
    let T := V.chosenPeriodMap hΓ '' locus V.data.numerical
    have hT (b) (hb : b ∈ T) : IsClosed (V.chosenPeriodMap hΓ ⁻¹' {b}) := by
      obtain ⟨x, hx, rfl⟩ := hb
      rw [V.locus_numerical_period_one hs hp] at hx
      exact hc x hx
    have hf : (⋃ b ∈ T, maximalMembers (inside (V.chosenPeriodMap hΓ ⁻¹' {b}))).Finite :=
      h.biUnion fun b hb => finite_maximalMembers_inside (hT b hb)
    apply finiteLocus_of_finite_max hs.1
    rw [V.maximal_numerical_period_one hs hp]
    apply hf.subset
    intro Z hZ
    obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
    have hb : V.chosenPeriodMap hΓ x ∈ T := ⟨x, mem_iUnion₂.mpr ⟨Z, hZ, hx⟩, rfl⟩
    refine mem_iUnion₂.mpr ⟨_, hb, V.special_in_chosen_fiber hΓ hs (hT _ hb) ⟨hZ.1, ?_⟩⟩
    exact fun _ hy => V.chosenPeriodMap_constant_on hΓ hs (V.period_zero_of_numerical_period_one hs hp hZ) hy hx

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hs : M.Smooth) (hk : M.ClassicallyCompact)

include hQ hI hs hk

theorem isClosed_chosen_fiber_compact (x : X) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x}) := by
  simpa only [image_singleton, V.forget_polarizedPeriodMap, M.value_point] using
    V.isClosed_period_preimage_finite hΓ hQ hI hs hk.projective
      (finite_singleton (V.polarizedPeriodMap hΓ (M.point x)))

/-- Finiteness concerns distinct period values. Their fibers may
have positive dimension. -/
theorem periodConclusion_iff_exceptional_periods_compact (hp : V.data.p (whole X) = 1) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) ↔
      (V.chosenPeriodMap hΓ '' {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}).Finite :=
  (V.periodConclusion_iff_numerical_compact_curve hΓ hQ hI hs hk hp.le).trans
    (V.finite_numerical_iff_exceptional_periods hΓ hs hp
      (fun x _ => V.isClosed_chosen_fiber_compact hΓ hQ hI hs hk x))

end ZilberPink.Coordinates.Variation
