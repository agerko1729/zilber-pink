import ZilberPink.BBTModularTransport
import ZilberPink.IntegralDomainGroup

/-!
# The canonical arithmetic group acts on each projected lattice
-/

namespace ZilberPink.Coordinates.WeightedVariation.MarkedProjection

open Set DomainQuotient
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {w : ℤ}
    {U W : WeightedVariation M w} (F : U.MarkedProjection W)

def change (e : RationalChange U.r) (he : F.P.Respects e.l) : RationalChange W.r where
  l := F.P.l e.l
  v := F.P.l e.v
  lv := by rw [← F.P.l_mul he,e.lv,F.P.l_one]
  vl := mul_eq_one_comm.mp (by rw [← F.P.l_mul he,e.lv,F.P.l_one])
  l_rat := by rw [F.entries]; exact fun i j => e.l_rat _ _
  v_rat := by rw [F.entries]; exact fun i j => e.v_rat _ _

theorem integral_change {e : RationalChange U.r} (he : F.P.Respects e.l) (hi : e.integral) :
    (F.change e he).integral := by
  refine ⟨?_,?_⟩
  · change ∀ i j, ∃ k : ℤ, (k:ℂ) = F.P.l e.l i j
    rw [F.entries]
    exact fun i j => hi.1 _ _
  change ∀ i j, ∃ k : ℤ, (k:ℂ) = F.P.l e.v i j
  rw [F.entries]
  exact fun i j => hi.2 _ _

def projectable (Γ : Subgroup (RationalChange W.r)) : Subgroup (RationalChange U.r) where
  carrier := {e | F.P.Respects e.l ∧ ∃ f ∈ Γ, F.P.l e.l = f.l}
  one_mem' := ⟨F.P.respects_one,1,Γ.one_mem,F.P.l_one⟩
  mul_mem' he hf := by
    obtain ⟨he,e,he',heq⟩ := he
    obtain ⟨hf,f,hf',hfq⟩ := hf
    refine ⟨he.mul hf,e*f,Γ.mul_mem he' hf',?_⟩
    rw [RationalChange.mul_l,F.P.l_mul he,heq,hfq,RationalChange.mul_l]
  inv_mem' {e} he := by
    obtain ⟨he,f,hf,heq⟩ := he
    change F.P.Respects e.v ∧ ∃ g ∈ Γ, F.P.l e.v = g.l
    rw [← Matrix.inv_eq_left_inv e.vl]
    refine ⟨he.inv e.det_left_ne_zero,f⁻¹,Γ.inv_mem hf,?_⟩
    rw [F.P.l_inv he e.det_left_ne_zero,heq,RationalChange.inv_l,Matrix.inv_eq_left_inv f.vl]

variable [IrreducibleSpace X] (hs : M.Smooth) (z : X)

theorem projectable_sup {Γ : Subgroup (RationalChange W.r)}
    (hΓ : ∀ e : RationalChange W.r, e.integral →
      (∀ v u, pairing (W.V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (W.V.Q z) v u) → e ∈ Γ) :
    U.V.monodromyGroup z ⊔ U.V.integralDomainGroup hs z ≤ F.projectable Γ := by
  apply sup_le
  · rintro _ ⟨γ,rfl⟩
    exact ⟨F.respects_transport γ,_,hΓ _ (W.V.transportChange_integral γ)
      (W.V.transportChange_isometry γ),F.l_transport γ⟩
  intro e he
  obtain ⟨hr,hg⟩ := F.maps_generic he.1.2
  let f := F.change e hr
  have hi := F.integral_change hr he.1.1
  refine ⟨hr,f,hΓ f hi ?_,rfl⟩
  have hU := U.V.polarized z z (U.V.covers z)
  have hW := W.V.polarized z z (W.V.covers z)
  have hmem : U.V.H z z ∈ frames (U.V.hodgeDomain z) :=
    ⟨⟨_,hU.mem_polarizedFrames⟩,(U.V.rational_genericGroup hs z).mem_real_orbit_self hU.basis,rfl⟩
  obtain ⟨C,hC,hc⟩ := (he.2 _).mpr hmem
  obtain ⟨B,hb⟩ := F.projected_lift hs ⟨C,hC⟩
  have hm : f.l * W.V.H z z ∈ polarizedFrames W.V.weight W.V.label (W.V.Q z) := by
    obtain ⟨_,H,hH,hBH⟩ := B.val.property
    refine ⟨(f.polarized_pushPairing hW).basis,H,hH,fun p => ?_⟩
    have hh := hb p
    change F.P.q.mulVec '' step U.V.label C.val p = _ at hh
    rw [hc,F.project_mul hr (F.projects z)] at hh
    exact hh.trans (hBH p)
  exact f.isometry_of_integral_similitude hi (W.V.genericGroup_le_similitudeGroup hs z hg) hW
    ((f.polarized_pushPairing hW).of_mem_polarizedFrames hm)

end
end ZilberPink.Coordinates.WeightedVariation.MarkedProjection
