import ZilberPink.PeriodFactorJoint
import ZilberPink.IntegralFlags
import ZilberPink.AANLoopChange

/-!
# Comparing two variations along every path

The integral identification in a reference marking need not
be invariant under all loops. Its orbit under loops is finite.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V W : Variation M r) {x z : X}

/-- The same integral isometry identifies all pairs of splittings
transported along a common path to the reference point. -/
structure PathIdentification (z : X) (e : RationalChange r) : Prop where
  weight : V.weight = W.weight
  label : V.label = W.label
  integral : e.integral
  isometry : ∀ v u, pairing (W.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u
  torus : ∀ x (γ : Path (M.point x) (M.point z)) t, t ≠ 0 →
    e.l * torusOperator V.weight V.label (V.transportedFrame γ).val t =
      torusOperator W.weight W.label (W.transportedFrame γ).val t * e.l

theorem pathIdentification_of_joint_max [IrreducibleSpace X] (hs : M.Smooth)
    (hw : V.weight = W.weight) (hl : V.label = W.label)
    (hm : (V.directSum W hw).dimPointLie z = (V.directSum W hw).data.g (whole X))
    {e : RationalChange r} (he : e ∈ integralFlagTransports V.label (V.Q z) (W.Q z) (V.H z z) (W.H z z)) :
    V.PathIdentification W z e := by
  have h := W.polarized z z (W.covers z)
  rw [← hw, ← hl] at h
  have hr : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat i j
    simp [← hq]
  refine ⟨hw, hl, he.1, he.2.1, fun _ γ _ ht => V.intertwines_transport_of_joint_max W hw hs hm e ?_ γ ht⟩
  intro t _
  rw [← hw, ← hl]
  exact (intertwine_torusOperator (V.polarized _ _ (V.covers z)) h hr he.2.2 t).symm

private noncomputable abbrev loopAction (z : X) :
    MulAction (FundamentalGroup M.Points (M.point z)) (RationalChange r) where
  smul g e := W.loopChange z g * e * (V.loopChange z g)⁻¹
  one_smul e := by change W.loopChange z 1 * e * (V.loopChange z 1)⁻¹ = e; simp
  mul_smul g h e := by
    change W.loopChange z (g*h) * e * (V.loopChange z (g*h))⁻¹ =
      W.loopChange z g * (W.loopChange z h * e * (V.loopChange z h)⁻¹) * (V.loopChange z g)⁻¹
    simp only [map_mul, mul_inv_rev, mul_assoc]

noncomputable def identificationLoops (z : X) (e : RationalChange r) : Subgroup (FundamentalGroup M.Points (M.point z)) :=
  letI := V.loopAction W z
  MulAction.stabilizer _ e

theorem mem_identificationLoops {g : FundamentalGroup M.Points (M.point z)} {e : RationalChange r} :
    g ∈ V.identificationLoops W z e ↔ W.loopChange z g * e = e * V.loopChange z g := by
  change W.loopChange z g * e * (V.loopChange z g)⁻¹ = e ↔ _
  exact mul_inv_eq_iff_eq_mul

namespace PathIdentification

variable {V W} {e : RationalChange r} (h : V.PathIdentification W z e)

include h

theorem reverse : W.PathIdentification V z e⁻¹ := by
  refine ⟨h.weight.symm, h.label.symm, ⟨h.integral.2, h.integral.1⟩, fun v u => ?_, fun y γ t ht => ?_⟩
  · simpa only [RationalChange.inv_l, Matrix.mulVec_mulVec, e.lv, Matrix.one_mulVec] using
      (h.isometry (e.v.mulVec v) (e.v.mulVec u)).symm
  have he := congrArg (fun T : Mat r => e.v * T * e.v) (h.torus y γ t ht)
  dsimp only at he
  rw [← mul_assoc e.v e.l, e.vl, one_mul, mul_assoc e.v, mul_assoc _ e.l, e.lv, mul_one] at he
  exact he.symm

theorem piece_image (γ : Path (M.point x) (M.point z)) (p : ℤ) :
    e.l.mulVec '' piece V.label (V.transportedFrame γ).val p = piece W.label (W.transportedFrame γ).val p := by
  have he := h.torus x γ
  rw [← h.weight] at he
  have hu := (V.transportedFrame γ).property
  have hv := (W.transportedFrame γ).property
  exact (WeightZeroMap.of_common_weight hu hv he).piece_image e.det_left_ne_zero hu hv p

theorem step_image (γ : Path (M.point x) (M.point z)) (p : ℤ) :
    e.l.mulVec '' step V.label (V.transportedFrame γ).val p = step W.label (W.transportedFrame γ).val p :=
  e.step_image (V.transportedFrame γ).property (W.transportedFrame γ).property (h.piece_image γ) p

theorem along (γ : Path (M.point x) (M.point z)) :
    (W.transportChange γ)⁻¹ * e * V.transportChange γ ∈
      integralFlagTransports V.label (V.Q x) (W.Q x) (V.H x x) (W.H x x) := by
  rw [← W.transportChange_symm]
  refine ⟨RationalChange.integral_comp (RationalChange.integral_comp (W.transportChange_integral γ.symm) h.integral)
    (V.transportChange_integral γ), fun v u => ?_, fun p => ?_⟩
  · simp only [RationalChange.mul_l, ← Matrix.mulVec_mulVec]
    exact (W.transportChange_isometry γ.symm _ _).trans ((h.isometry _ _).trans (V.transportChange_isometry γ v u))
  rw [W.transportChange_symm]
  change (((W.transportChange γ).reverse.comp e).comp (V.transportChange γ)).l.mulVec '' _ = _
  rw [RationalChange.comp_image, RationalChange.comp_image, ← V.step_transportedFrame, h.step_image, h.label]
  exact (W.transportChange γ).reverse_image (W.step_transportedFrame γ p).symm

theorem finiteIndex : (V.identificationLoops W z e).FiniteIndex := by
  letI := V.loopAction W z
  have hv := (V.polarized z z (V.covers z)).mem_polarizedFrames
  have hw := (W.polarized z z (W.covers z)).mem_polarizedFrames
  rw [← h.weight, ← h.label] at hw
  have hf : (MulAction.orbit (FundamentalGroup M.Points (M.point z)) e).Finite := by
    refine (finite_integralFlagTransports hv hw).subset ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨γ, he⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at he
    subst g
    change W.transportChange γ * e * (V.transportChange γ)⁻¹ ∈ _
    simpa only [transportChange_symm, inv_inv] using h.along γ.symm
  change (MulAction.stabilizer (FundamentalGroup M.Points (M.point z)) e).FiniteIndex
  rw [Subgroup.finiteIndex_iff, MulAction.index_stabilizer]
  exact ((ncard_pos hf).mpr ⟨e, MulAction.mem_orbit_self e⟩).ne'

theorem quotient [IrreducibleSpace X] (hs : M.Smooth) : V.LocalHodgeQuotient W :=
  (V.subobject_of_transported W h.weight hs z e⁻¹.l (e⁻¹).map_l_aut (e⁻¹).flatEquiv.injective h.reverse.torus).quotient

end PathIdentification
end ZilberPink.Coordinates.Variation
