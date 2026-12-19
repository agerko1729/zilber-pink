import ZilberPink.BBTModularProjection
import ZilberPink.GenericMarking
import ZilberPink.HodgeDomainRegular

/-!
# Reference groups and real orbits under a marked projection
-/

namespace ZilberPink.Coordinates.WeightedVariation.MarkedProjection

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {w : ℤ}
    {U W : WeightedVariation M w} (F : U.MarkedProjection W) {x z : X}

theorem l_transport (γ : Path (M.point x) (M.point z)) :
    F.P.l (U.V.transportChange γ).l = (W.V.transportChange γ).l := F.P.l_eq (F.transport γ)

theorem respects_transport (γ : Path (M.point x) (M.point z)) :
    F.P.Respects (U.V.transportChange γ).l := by
  rw [MTQuotient.Respects,F.l_transport,F.transport]

theorem maps_generic {T : Mat U.r} (ht : T ∈ U.V.genericGroup z) :
    F.P.Respects T ∧ F.P.l T ∈ W.V.genericGroup z := by
  obtain ⟨x,γ,B,hB,rfl⟩ := ht
  have hU := (U.V.polarized x x (U.V.covers x)).basis
  have hW := (W.V.polarized x x (W.V.covers x)).basis
  change B ∈ pointGroup U.V.weight _ _ at hB
  rw [U.weight] at hB
  have hr := (F.compatible x).respects_pointGroup hU hB
  have hm := (F.compatible x).maps_pointGroup hU hW hB
  have hg := F.respects_transport γ
  have hk := F.respects_transport γ.symm
  rw [U.V.transportChange_symm_l] at hk
  refine ⟨(hg.mul hr).mul hk,x,γ,F.P.l B,?_,?_⟩
  · change F.P.l B ∈ pointGroup W.V.weight _ _
    rwa [W.weight]
  rw [RationalChange.act,RationalChange.act,F.P.l_mul (hg.mul hr),F.P.l_mul hg,
    ← U.V.transportChange_symm_l,F.l_transport,F.l_transport,W.V.transportChange_symm_l]

theorem maps_real {T : Mat U.r} (ht : T ∈ realIdentityGroup (U.V.genericGroup z)) :
    F.P.l T ∈ realIdentityGroup (W.V.genericGroup z) := by
  have h := JoinedIn.map ht F.P.l.continuous_of_finiteDimensional
  rw [F.P.l_one] at h
  refine h.mono ?_
  rintro _ ⟨A,⟨ha,he⟩,rfl⟩
  refine ⟨(F.maps_generic ha).2,?_⟩
  rw [F.entries]
  exact congrArg (fun B : Mat U.r => B.submatrix F.idx F.idx) he

theorem project_mul {T B : Mat U.r} (hr : F.P.Respects T) {C : Mat W.r}
    (he : ∀ p, F.P.q.mulVec '' step U.V.label B p = step W.V.label C p) (p : ℤ) :
    F.P.q.mulVec '' step U.V.label (T*B) p = step W.V.label (F.P.l T * C) p := by
  rw [show step U.V.label (T*B) p = T.mulVec '' step U.V.label B p from columnSpace_mul ..,
    show step W.V.label (F.P.l T * C) p = (F.P.l T).mulVec '' step W.V.label C p from columnSpace_mul ..,
    ← he,image_image,image_image]
  unfold MTQuotient.Respects at hr
  simp only [Matrix.mulVec_mulVec,hr]

theorem projected_lift [IrreducibleSpace X] (hs : M.Smooth) (C : U.V.hodgeDomain z) :
    ∃ B : W.V.hodgeDomain z, ∀ p, F.P.q.mulVec '' step U.V.label C.val.val p = step W.V.label B.val.val p := by
  obtain ⟨_,T,ht,he⟩ := C.property
  have hr := (F.maps_generic (realIdentityGroup_subset ht)).1
  have hT := F.maps_real ht
  have hB := (W.V.polarized z z (W.V.covers z)).of_real_similitude_group
    (W.V.genericGroup_le_similitudeGroup hs z) hT
  refine ⟨⟨⟨_,hB.mem_polarizedFrames⟩,hB.basis,_,hT,fun _ => rfl⟩,fun p => ?_⟩
  rw [he]
  exact F.project_mul hr (F.projects z) p

end
end ZilberPink.Coordinates.WeightedVariation.MarkedProjection
