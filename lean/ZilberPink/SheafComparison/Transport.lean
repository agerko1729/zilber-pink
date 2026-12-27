import ZilberPink.SheafComparison.Stalks
import ZilberPink.RemarkingLevel
import ZilberPink.PolarizationSum
import ZilberPink.ConnectedLevelData
import ZilberPink.MOMatrixGroup
import ZilberPink.RemarkingData
import ZilberPink.MarkedImage

/-!
# Transport and level under an integral isomorphism of filtered variations

In the two parallel frames along a path, the fiber isomorphism is
locally constant. At its endpoint the transported flags therefore
agree after applying the isomorphism there. The Hodge pieces are
recovered from the flags and their conjugates in the common weight.
-/

namespace ZilberPink.Coordinates.Variation.FlatFlagIso
open Filter Set unitInterval DomainQuotient
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V W : Variation M r} (u : V.FlatFlagIso W) {x y z : X}

theorem pieces (x : X) (p : ℤ) :
    (u.e x).l.mulVec '' piece V.label (V.H x x) p = piece W.label (W.H x x) p := by
  have h := (u.e x).polarized_pushPairing (V.polarized x x (V.covers x))
  refine (columnSpace_mul _ _ _).symm.trans ?_
  change piece V.label ((u.e x).l * V.H x x) p = _
  ext v
  rw [h.piece_iff_steps, (W.polarized x x (W.covers x)).piece_iff_steps,
    u.flags, u.flags, u.weight]

theorem intertwines (γ : Path (M.point x) (M.point y)) :
    u.e y * V.transportChange γ = W.transportChange γ * u.e x := by
  let P := fun t : I => M.value (γ t)
  let K := fun t : I => (W.transportAlong γ t)⁻¹ * u.e (P t) * V.transportAlong γ t
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    let A := fun q => ∀ (hv : q ∈ V.patch (P t)) (hw : q ∈ W.patch (P t)),
      u.e (P t) * V.transition hv (V.covers q) = W.transition hw (W.covers q) * u.e q
    have ha : ∀ᶠ s in 𝓝 t, A (P s) :=
      (γ.continuous.tendsto t).eventually ((M.eventually_point_iff (P t) (A ∘ M.value)).mpr (u.flat _))
    filter_upwards [ha, V.transportAlong_near γ t, W.transportAlong_near γ t] with s h hv hw
    obtain ⟨hv, he⟩ := hv
    obtain ⟨hw, hf⟩ := hw
    change V.transition hv (V.covers (P s)) * V.transportAlong γ s = V.transportAlong γ t at he
    change W.transition hw (W.covers (P s)) * W.transportAlong γ s = W.transportAlong γ t at hf
    unfold K
    rw [← he, ← hf, mul_inv_rev]
    simp only [mul_assoc]
    rw [← mul_assoc (u.e (P t)), h hv hw, mul_assoc, inv_mul_cancel_left]
  have h₀ : RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ)) = 1 := by
    apply RationalChange.eq_of_left_eq
    simp [RationalChange.ofLattice, LinearMap.toMatrix'_id]
  have he : (W.transportChange γ)⁻¹ * u.e y * V.transportChange γ = u.e x := by
    simpa only [K, P, transportAlong_zero, transportAlong_one, h₀, inv_one, one_mul, mul_one,
      Path.source, Path.target, ProjectiveModel.value_point] using hc.apply_eq_of_preconnectedSpace 1 0
  rw [← he, mul_assoc, mul_inv_cancel_left]

theorem transportChange (γ : Path (M.point x) (M.point y)) :
    W.transportChange γ = u.e y * V.transportChange γ * (u.e x)⁻¹ :=
  eq_mul_inv_iff_mul_eq.mpr (u.intertwines γ).symm

private theorem step_mul_eq {a b : Fin r → ℤ} {A B : Mat r} {p : ℤ}
    (h : step a A p = step b B p) (C : Mat r) : step a (C * A) p = step b (C * B) p :=
  (columnSpace_mul ..).trans ((congrArg (C.mulVec '' ·) h).trans (columnSpace_mul ..).symm)

theorem transported_flags (γ : Path (M.point x) (M.point y)) (p : ℤ) :
    step V.label ((u.e y).l * (V.transportedFrame γ).val) p =
      step W.label (W.transportedFrame γ).val p := by
  change step V.label ((u.e y).l * ((V.transportChange γ).l * V.H x x)) p = _
  rw [← mul_assoc, ← RationalChange.mul_l, u.intertwines, RationalChange.mul_l, mul_assoc]
  exact step_mul_eq (u.flags x p) (W.transportChange γ).l

theorem monodromyGroup_eq (z : X) : W.monodromyGroup z = (u.e z).conjugateGroup (V.monodromyGroup z) := by
  apply le_antisymm
  · rintro _ ⟨γ, rfl⟩
    rw [u.transportChange, (u.e z).conj_mem_conjugateGroup]
    exact ⟨γ, rfl⟩
  · rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨γ, u.transportChange γ⟩

theorem monodromyGroup_le {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ) :
    W.monodromyGroup z ≤ (u.e z).conjugateGroup Γ := by
  rw [u.monodromyGroup_eq]
  exact (u.e z).conjugateGroup_mono hΓ

theorem algebraicMonodromy_eq (z : X) :
    W.algebraicMonodromy z = (u.e z).act '' V.algebraicMonodromy z := by
  have hm (e : RationalChange r) (Γ : Subgroup (RationalChange r)) :
      MapsTo e.act (matrixClosure Γ) (matrixClosure (e.conjugateGroup Γ)) := by
    apply matrixClosure_le Γ (e.rational_preimage (rational_matrixClosure _))
    exact fun g hg => mem_matrixClosure _ ((e.conj_mem_conjugateGroup Γ g).mpr hg)
  let e := u.e z
  unfold algebraicMonodromy
  rw [u.monodromyGroup_eq]
  have h := hm e⁻¹ (e.conjugateGroup (V.monodromyGroup z))
  rw [e.inv_conjugateGroup] at h
  exact subset_antisymm (fun T ht => ⟨_, h ht, e.act_reverse T⟩)
    (image_subset_iff.mpr (hm e _))

theorem transportedGroup_eq (γ : Path (M.point x) (M.point y)) :
    (W.transportChange γ).act '' W.markedGroup x x =
      (u.e y).act '' ((V.transportChange γ).act '' V.markedGroup x x) := by
  have h : (u.e x).act '' V.markedGroup x x = W.markedGroup x x := by
    unfold markedGroup
    rw [u.weight]
    exact (u.e x).pointGroup_eq (u.pieces x)
  have ha (e f : RationalChange r) : (fun T => e.act (f.act T)) = (e * f).act := by
    funext T
    change e.l * (f.l * T * f.v) * e.v = (e.l * f.l) * T * (f.v * e.v)
    simp only [mul_assoc]
  rw [← h, image_image, image_image, ha, ha, u.intertwines]

theorem genericGroup_eq (z : X) : W.genericGroup z = (u.e z).act '' V.genericGroup z := by
  apply Subset.antisymm
  · rintro T ⟨x, γ, hT⟩
    rw [u.transportedGroup_eq γ] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    exact ⟨S, ⟨x, γ, hS⟩, rfl⟩
  · rintro _ ⟨S, ⟨x, γ, hS⟩, rfl⟩
    refine ⟨x, γ, ?_⟩
    rw [u.transportedGroup_eq γ]
    exact mem_image_of_mem _ hS

theorem realIdentityGroup_eq (z : X) :
    realIdentityGroup (W.genericGroup z) = (u.e z).act '' realIdentityGroup (V.genericGroup z) := by
  let e := u.e z
  rw [u.genericGroup_eq z]
  have h : MapsTo e.reverse.act (e.act '' V.genericGroup z) (V.genericGroup z) := by
    rintro _ ⟨T, ht, rfl⟩
    rwa [e.reverse_act]
  exact subset_antisymm (fun T ht => ⟨_, e.reverse.maps_realIdentityGroup h ht, e.act_reverse T⟩)
    (image_subset_iff.mpr (e.maps_realIdentityGroup (mapsTo_image _ _)))

private theorem integral_conj_iff (z : X) (t : RationalChange r) :
    (u.e z * t * (u.e z)⁻¹).integral ↔ t.integral := by
  let e := u.e z
  have hi := u.integral z
  have hj : e⁻¹.integral := ⟨hi.2, hi.1⟩
  constructor
  · intro h
    have ht : (e⁻¹ * (e * t * e⁻¹) * e).integral :=
      RationalChange.integral_comp (RationalChange.integral_comp hj h) hi
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using ht
  · exact fun h => RationalChange.integral_comp (RationalChange.integral_comp hi h) hj

private theorem group_eq (e : RationalChange r) {G H : Subgroup (RationalChange r)}
    (h : ∀ t, e * t * e⁻¹ ∈ H ↔ t ∈ G) : H = e.conjugateGroup G := by
  ext t
  rw [e.mem_conjugateGroup, ← h]
  simp [mul_assoc]

variable [IrreducibleSpace X] (hs : M.Smooth)

theorem integralGenericGroup_eq (z : X) :
    W.integralGenericGroup hs z = (u.e z).conjugateGroup (V.integralGenericGroup hs z) := by
  apply group_eq
  intro t
  rw [mem_integralGenericGroup, mem_integralGenericGroup, u.integral_conj_iff, u.genericGroup_eq]
  exact and_congr Iff.rfl (Function.LeftInverse.injective (u.e z).reverse_act).mem_set_image

theorem integralIdentityGroup_eq (z : X) :
    W.integralIdentityGroup hs z = (u.e z).conjugateGroup (V.integralIdentityGroup hs z) := by
  apply group_eq
  intro t
  change (u.e z * t * (u.e z)⁻¹).integral ∧ (u.e z).act t.l ∈ realIdentityGroup (W.genericGroup z) ↔
    t.integral ∧ t.l ∈ realIdentityGroup (V.genericGroup z)
  rw [u.integral_conj_iff, u.realIdentityGroup_eq]
  exact and_congr Iff.rfl (Function.LeftInverse.injective (u.e z).reverse_act).mem_set_image

include hs

/-- Frames of the two reference domains can have different column
labels. Compare the translated flags and invertibility. -/
theorem frames_iff (z : X) {A D : Mat r} (hd : A.det ≠ 0 ↔ D.det ≠ 0)
    (he : ∀ p, step V.label ((u.e z).l * A) p = step W.label D p) :
    D ∈ frames (W.hodgeDomain z) ↔ A ∈ frames (V.hodgeDomain z) := by
  let e := u.e z
  have hi : Function.LeftInverse (e.v * ·) (e.l * ·) := fun _ => by simp only [← mul_assoc, e.vl, one_mul]
  have hf : e.l * A ∈ orbitFrames V.label (realIdentityGroup (W.genericGroup z)) (e.l * V.H z z) ↔
      A ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup z)) (V.H z z) := by
    rw [u.genericGroup_eq z, ← e.image_real_orbit]
    exact hi.injective.mem_set_image
  have hr (T : Mat r) (p : ℤ) :
      step V.label (T * (e.l * V.H z z)) p = step W.label (T * W.H z z) p :=
    step_mul_eq (u.flags z p) T
  have hA : (e.l * A).det ≠ 0 ↔ D.det ≠ 0 := by
    rw [Matrix.det_mul, mul_ne_zero_iff, and_iff_right e.det_left_ne_zero, hd]
  rw [W.frames_hodgeDomain hs, V.frames_hodgeDomain hs, ← hf]
  simp only [orbitFrames, mem_setOf_eq, hA, hr, show ∀ p, step V.label (e.l * A) p = _ from he]

private theorem translated_frames (z : X) (A : Mat r) :
    (u.e z).act A * W.H z z ∈ frames (W.hodgeDomain z) ↔
      A * V.H z z ∈ frames (V.hodgeDomain z) := by
  apply u.frames_iff hs
  · rw [Matrix.det_mul, Matrix.det_mul, (u.e z).det_act, mul_ne_zero_iff, mul_ne_zero_iff,
      and_iff_left (V.polarized z z (V.covers z)).basis, and_iff_left (W.polarized z z (W.covers z)).basis]
  intro p
  have he : (u.e z).act A * ((u.e z).l * V.H z z) = (u.e z).l * (A * V.H z z) := by
    unfold RationalChange.act
    rw [mul_assoc, ← mul_assoc (u.e z).v, (u.e z).vl, one_mul, mul_assoc]
  rw [← he]
  exact step_mul_eq (u.flags z p) _

theorem domainStabilizer_eq (z : X) :
    W.domainStabilizer z = (u.e z).conjugateGroup (V.domainStabilizer z) := by
  let e := u.e z
  apply group_eq
  intro t
  have hf (A : Mat r) : e.act A * W.H z z ∈ frames (W.hodgeDomain z) ↔
      A * V.H z z ∈ frames (V.hodgeDomain z) := u.translated_frames hs z A
  have he (A : Mat r) : (e * t * e⁻¹).l * (e.act A * W.H z z) ∈ frames (W.hodgeDomain z) ↔
      t.l * (A * V.H z z) ∈ frames (V.hodgeDomain z) := by
    change e.act t.l * (e.act A * W.H z z) ∈ _ ↔ _
    rw [← mul_assoc, ← e.act_mul, hf, mul_assoc]
  have ha (T : Variation M r) (D : Mat r) : ∃ A, A * T.H z z = D :=
    ⟨D * (T.H z z)⁻¹, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr
      (T.polarized z z (T.covers z)).basis)⟩
  constructor
  · intro h D
    obtain ⟨A, rfl⟩ := ha V D
    exact (he A).symm.trans ((h _).trans (hf A))
  · intro h D
    obtain ⟨A, rfl⟩ := ha W D
    rw [← e.act_reverse A]
    exact (he _).trans ((h _).trans (hf _).symm)

theorem integralDomainGroup_eq (z : X) :
    W.integralDomainGroup hs z = (u.e z).conjugateGroup (V.integralDomainGroup hs z) := by
  apply group_eq
  intro t
  simp only [integralDomainGroup, Subgroup.mem_inf, u.integralGenericGroup_eq hs z, u.domainStabilizer_eq hs z,
    RationalChange.conj_mem_conjugateGroup]

variable {Γ : Subgroup (RationalChange r)}

theorem preservesDomain_iff :
    W.PreservesDomain z ((u.e z).conjugateGroup Γ) ↔ V.PreservesDomain z Γ := by
  rw [Variation.preservesDomain_iff, Variation.preservesDomain_iff, u.domainStabilizer_eq hs z]
  constructor
  · intro h
    have hh := (u.e z)⁻¹.conjugateGroup_mono h
    simpa only [RationalChange.inv_conjugateGroup] using hh
  · exact (u.e z).conjugateGroup_mono

theorem domainLevel_iff :
    W.DomainLevel hs z ((u.e z).conjugateGroup Γ) ↔ V.DomainLevel hs z Γ := by
  rw [DomainLevel, DomainLevel, u.preservesDomain_iff hs, u.integralGenericGroup_eq hs z,
    RationalChange.relIndex_conjugateGroup]

theorem arithmeticLevel_iff :
    W.ArithmeticLevel hs z ((u.e z).conjugateGroup Γ) ↔ V.ArithmeticLevel hs z Γ := by
  rw [ArithmeticLevel, ArithmeticLevel, u.preservesDomain_iff hs, u.integralDomainGroup_eq hs z,
    RationalChange.commensurable_conjugateGroup_iff]

end
end ZilberPink.Coordinates.Variation.FlatFlagIso

/-!
## Numerical data under a flat change of frames
-/

namespace ZilberPink.Coordinates.Variation.FlatFlagIso
open Filter Set
open scoped Topology
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  {V W : Variation M r} (u : FlatFlagIso V W)

theorem steps (x : X) (p : ℤ) :
    (u.e x).l.mulVec '' step V.label (V.H x x) p = step W.label (W.H x x) p :=
  (columnSpace_mul _ _ _).symm.trans (u.flags x p)

/-- Apply a square of changes of frame to equal filtrations. -/
private theorem square_step {e f g h : RationalChange r} (he : e * f = g * h)
    {A B : Set (Vec r)} (hs : h.l.mulVec '' A = B) :
    e.l.mulVec '' (f.l.mulVec '' A) = g.l.mulVec '' B := by
  have hm : e.l * f.l = g.l * h.l := congrArg RationalChange.l he
  rw [← hs, image_image, image_image]
  simp only [Matrix.mulVec_mulVec, hm]

include u in
theorem periodTest_eq : V.periodTest = W.periodTest := by
  funext Z k
  apply propext
  rw [V.periodTest_iff_preferred, W.periodTest_iff_preferred]
  refine exists_congr fun f => and_congr_right fun hf => and_congr_right fun _ => ?_
  let i := f 0
  have hv := hf.eventually_of_near (V.openPatch i i (V.covers i))
  have hw := hf.eventually_of_near (W.openPatch i i (W.covers i))
  have he {A B : Vec k → Mat r} (hA : HorizontalFrame V.label (V.H i ∘ f) A)
      (hB : HorizontalFrame W.label (W.H i ∘ f) B) : flagKernel V.label A = flagKernel W.label B := by
    apply (u.e i).flagKernel_eq hA.analytic hA.flags.self_of_nhds.1 hB.analytic hB.flags.self_of_nhds.1
    filter_upwards [hA.flags, hB.flags, hv, hw, hf.eventually_of_near (u.flat i)] with t ha hb ht ht' he p
    rw [ha.2, hb.2]
    change (u.e i).l.mulVec '' step V.label (V.H i (f t)) p = step W.label (W.H i (f t)) p
    rw [← V.transition_step ht (V.covers (f t)), ← W.transition_step ht' (W.covers (f t))]
    exact square_step (he ht ht') (u.steps (f t) p)
  constructor
  · rintro ⟨A, ha, hk⟩
    obtain ⟨B, hb⟩ := W.transversality i k f hf hw
    exact ⟨B, hb, (he ha hb).symm.trans_le hk⟩
  · rintro ⟨B, hb, hk⟩
    obtain ⟨A, ha⟩ := V.transversality i k f hf hv
    exact ⟨A, ha, (he ha hb).trans_le hk⟩

include u in
theorem data_eq [IrreducibleSpace X] : V.data = W.data := by
  have hg : V.groupTest = W.groupTest := by
    funext Z k
    apply propext
    unfold groupTest
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [u.weight]
    exact (u.e x).group_rank (u.pieces x)
  have ha : V.domainTest = W.domainTest := by
    funext Z k
    apply propext
    unfold domainTest
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [u.weight]
    exact (u.e x).domain_rank (u.pieces x) (u.steps x)
  unfold data
  rw [hg, ha, u.periodTest_eq]

end ZilberPink.Coordinates.Variation.FlatFlagIso
