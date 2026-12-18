import ZilberPink.GenericMarking
import ZilberPink.GradingEquations
import ZilberPink.PeriodClosure
import ZilberPink.RegularControl

/-!
# Domain dimension at most one in arbitrary lattice rank

Use the generic group in the reference marking. A group of
isometries preserving it takes transported tori back into that
group. In a preferred marking a local group bound gives the
necessary slice equations with tangent kernel bounded by the
generic domain dimension.
-/

namespace ZilberPink.Coordinates.Variation

open ComplexGerms Filter LowerGauge Module Set
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {x z : X} {Γ : Subgroup (RationalChange r)}
  (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
  (hG : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))

include hQ hG in
private theorem chosenImage_pullback_splitting (γ : Path (M.point x) (M.point z))
    {B : Mat r} (hB : B ∈ V.chosenImage hΓ (whole X)) :
    ∃ D : Mat r, Polarized V.weight V.label (V.Q x) D ∧
      hodgeTorus V.weight V.label D ⊆ V.genericGroup x ∧
      ∀ p, step V.label ((V.transportChange γ).v * B) p = step V.label D p := by
  obtain ⟨_, y, _, δ, e, he, hf⟩ := (V.mem_chosenImage_iff hΓ _ _).mp hB
  let F := (V.transportChange γ.symm).comp (e.comp (V.transportChange δ))
  let D := F.l * V.H y y
  have hd : Polarized V.weight V.label (V.Q x) D := by
    apply (V.polarized _ _ (V.covers y)).of_rational_isometry (V.polarized _ _ (V.covers x)) F
    intro v u
    change pairing (V.Q x) (((V.transportChange γ.symm).l * (e.l * (V.transportChange δ).l)).mulVec v)
      (((V.transportChange γ.symm).l * (e.l * (V.transportChange δ).l)).mulVec u) = _
    simp only [← Matrix.mulVec_mulVec]
    exact (V.transportChange_isometry γ.symm _ _).trans ((hQ e he _ _).trans (V.transportChange_isometry δ _ _))
  refine ⟨D, hd, (torus_le_pointGroup _ _ _).trans ?_, fun p => ?_⟩
  · have hp : F.act '' V.markedGroup y y = pointGroup V.weight V.label D :=
      F.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
    rw [← hp]
    rintro _ ⟨T, ht, rfl⟩
    unfold F
    rw [RationalChange.comp_act, RationalChange.comp_act]
    exact V.transport_maps_genericGroup γ.symm (hG e he ⟨y, δ, T, ht, rfl⟩)
  · have hh : step V.label D p = F.l.mulVec '' step V.label (V.H y y) p := columnSpace_mul _ _ _
    rw [hh, show F = (V.transportChange γ.symm).comp (e.comp (V.transportChange δ)) from rfl,
      RationalChange.comp_image, ← hf, V.transportChange_symm_l]
    exact columnSpace_mul _ _ _

include hQ hG in
/-- At a transported polarized splitting, the slice lies in
the zero set of holomorphic equations whose tangent kernel
has dimension at most the generic orbit rank. -/
theorem exists_slice_equations (hs : M.Smooth) (γ : Path (M.point x) (M.point z)) :
    ∃ (m : ℕ) (g : Mat r → Vec m), AnalyticAt ℂ g 1 ∧ g 1 = 0 ∧
      (finrank ℂ (fderiv ℂ g 1).ker : ℤ) ≤ V.data.a (whole X) ∧
      ∀ R ∈ flagSlice V.label (V.chosenImage hΓ (whole X)) (V.transportedFrame γ).val, g R = 0 := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  obtain ⟨y, hy, _, hi, hgerm, _, hr, _⟩ := V.local_control (Y := whole X) A (V.covers x)
    (V.openPatch x x (V.covers x))
  have htor := (torus_le_pointGroup V.weight V.label (V.H x x)).trans (hgerm.self (mem_univ x)).2
  obtain ⟨m, g, hg, hg₀, hk, h⟩ :=
    exists_group_equations (V.markedGroup_rational hi) (V.polarized _ _ (V.covers x)) htor
  rw [hr] at hk
  refine ⟨m, g, hg, hg₀, hk.trans ((V.domain_isGreatest (whole X)).2 ⟨y, hy, rfl⟩), ?_⟩
  rintro R ⟨hR, hl, hm⟩
  obtain ⟨D, hD, ht, he⟩ := V.chosenImage_pullback_splitting hΓ hQ hG γ hm
  apply h R hR hl hD (ht.trans (V.genericGroup_subset_of_germ hs hgerm))
  change ∀ p, step V.label ((V.transportChange γ).v * ((V.transportChange γ).l * V.H x x * R)) p =
    step V.label D p at he
  simpa only [← mul_assoc, RationalChange.vl, one_mul] using he

include hQ hG in
/-- At any other representative the equations need only hold
locally. Add the inverse identity to the pulled-back equations
to keep the same tangent bound. -/
theorem exists_slice_equations_at (hs : M.Smooth) {C : Mat r}
    (hC : C ∈ V.chosenImage hΓ (whole X)) :
    ∃ (m : ℕ) (g : Mat r → Vec m), AnalyticAt ℂ g 1 ∧ g 1 = 0 ∧
      (finrank ℂ (fderiv ℂ g 1).ker : ℤ) ≤ V.data.a (whole X) ∧
      ∀ᶠ R in 𝓝 1, R ∈ flagSlice V.label (V.chosenImage hΓ (whole X)) C → g R = 0 := by
  letI := M.pathConnected_points
  obtain ⟨D, ⟨x, _, hx⟩, rfl⟩ := hC
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := V.transportedFrame γ
  have he := V.chosenPeriodMap_eq_class hΓ γ
  obtain ⟨f, q, hf, hq, hf₀, hq₀, _, hl⟩ :=
    V.biholomorphicAt_flagSlice hΓ (whole X) B.property D.property (he.symm.trans hx)
  obtain ⟨m, g, hg, hg₀, hk, ht⟩ := V.exists_slice_equations hΓ hQ hG hs γ
  let e := (finBasis ℂ (Vec m × Mat r)).equivFun.toContinuousLinearEquiv
  let H := fun R => e (g (q R), R - f (q R))
  have ha : AnalyticAt ℂ H 1 := (e.toContinuousLinearMap.analyticAt _).comp
    ((hg.comp_of_eq hq hq₀).prod (analyticAt_id.sub (hf.comp_of_eq hq hq₀)))
  have hd (U) : fderiv ℂ H 1 U =
      e (fderiv ℂ g 1 (fderiv ℂ q 1 U), U - fderiv ℂ f 1 (fderiv ℂ q 1 U)) := by
    have hg' : HasFDerivAt g (fderiv ℂ g 1) (q 1) := by rw [hq₀]; exact hg.differentiableAt.hasFDerivAt
    have hf' : HasFDerivAt f (fderiv ℂ f 1) (q 1) := by rw [hq₀]; exact hf.differentiableAt.hasFDerivAt
    have hq' := hq.differentiableAt.hasFDerivAt
    have hp := (hg'.comp _ hq').prodMk ((hasFDerivAt_id (𝕜 := ℂ) (1 : Mat r)).sub (hf'.comp _ hq'))
    exact DFunLike.congr_fun (e.toContinuousLinearMap.hasFDerivAt.comp _ hp).fderiv U
  let K := (fderiv ℂ H 1).ker
  have hK (U : K) : fderiv ℂ q 1 U ∈ (fderiv ℂ g 1).ker ∧
      U.val = fderiv ℂ f 1 (fderiv ℂ q 1 U) := by
    have he := e.map_eq_zero_iff.mp ((hd U.val).symm.trans U.property)
    exact ⟨congrArg Prod.fst he, sub_eq_zero.mp (congrArg Prod.snd he)⟩
  let L := ((fderiv ℂ q 1).toLinearMap.comp K.subtype).codRestrict (fderiv ℂ g 1).ker (fun U => (hK U).1)
  have hi : Function.Injective L := by
    intro U W he
    apply Subtype.ext
    exact (hK U).2.trans ((congrArg (fderiv ℂ f 1) (congrArg Subtype.val he)).trans (hK W).2.symm)
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  refine ⟨_, H, ha, ?_, le_trans (by exact_mod_cast hb) hk, ?_⟩
  · simp only [H, hq₀, hg₀, hf₀, sub_self]
    exact map_zero e
  · filter_upwards [hl] with R h hR
    simp only [H, ht _ (h hR).1, (h hR).2, sub_self]
    exact map_zero e

include hQ hG in
theorem regularAt_slice_domain_le_one_pos (hs : M.Smooth) (ha : V.data.a (whole X) ≤ 1)
    (hp : 0 < V.data.p (whole X)) {C : Mat r} (hC : C ∈ V.chosenImage hΓ (whole X)) :
    RegularAt (flagSlice V.label (V.chosenImage hΓ (whole X)) C) 1 1 := by
  obtain ⟨m, g, hg, hg₀, hk, ht⟩ := V.exists_slice_equations_at hΓ hQ hG hs hC
  obtain ⟨_, f, hf, h₀, hmem, hn⟩ := V.exists_varying_slice_at hΓ hs hp hC
  exact regularAt_one hg (ht.mono fun _ h hy => (h hy).trans hg₀.symm)
    (by exact_mod_cast hk.trans ha) hf h₀ hmem hn

include hQ hI hG in
theorem liftedSingular_empty_domain_le_one (hs : M.Smooth) (ha : V.data.a (whole X) ≤ 1) :
    V.liftedSingular hΓ = ∅ := by
  by_cases hp : V.data.p (whole X) = 0
  · exact V.liftedSingular_empty_period_zero hΓ hQ hI hs hp
  have hn : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  apply eq_empty_of_forall_notMem
  rintro _ ⟨⟨x, rfl⟩, C, he, hb⟩
  have hc : C.val ∈ V.chosenImage hΓ (whole X) := ⟨C, ⟨x, mem_univ x, he.symm⟩, rfl⟩
  exact hb ⟨1, V.regularAt_slice_domain_le_one_pos hΓ hQ hG hs ha (by omega) hc⟩

include hQ hI hfree hG in
/-- In every lattice rank, both classes are empty when the
domain has dimension at most one and the torsion-free group
of integral isometries preserves the generic group. -/
theorem closureConclusion_domain_le_one (hs : M.Smooth) (ha : V.data.a (whole X) ≤ 1) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.closureSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.closureSingular hΓ) :=
  V.chosen_empty_of_tests hΓ hs (V.closureSingular_preimage_empty_of_lifted hΓ hQ hI hfree
    (V.liftedSingular_empty_domain_le_one hΓ hQ hI hG hs ha)) (V.imageNumerical_empty_of_domain_le_one hs ha z)

/-- For the monodromy quotient, only torsion-freeness remains
as a condition on the group. -/
theorem closureConclusion_monodromy_domain_le_one (z : X)
    (hfree : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1)
    (hs : M.Smooth) (ha : V.data.a (whole X) ≤ 1) :
    let hΓ : V.monodromyGroup z ≤ V.monodromyGroup z := le_rfl
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.closureSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.closureSingular hΓ) := by
  refine V.closureConclusion_domain_le_one (z := z) le_rfl ?_ ?_ hfree
    (V.monodromy_maps_genericGroup z) hs ha
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_isometry γ
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_integral γ

end ZilberPink.Coordinates.Variation
