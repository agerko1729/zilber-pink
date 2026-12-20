import ZilberPink.PermutedSpinDefs
import ZilberPink.FrickeIdealConnected
import ZilberPink.AANLoopChange

/-!
# A rational simple ideal has no locally constant vectors in the middle filtration step

The adjoints of such vectors preserve the flag germ. Transport to the
reference marking and intersect with the invisible Lie ideal. Simplicity
would force the entire rational ideal to have bounded monodromy orbits.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

variable {i x : Space P}

theorem ad_parabolic_of_step_zero (hi : x ∈ D.moving.variation.patch i) {u : Vec D.s}
    (hu : u ∈ step D.moving.label (D.moving.H i x) 0) :
    D.E.adjointMap ℂ u ∈ parabolic D.moving.label (D.moving.H i x) := by
  have hd := D.moving.basis i x hi
  have h : WeightZeroMap D.E.bracketMatrix D.moving.label (D.moving.H i x)
      (EndHodge.label D.moving.label) (EndHodge.action (D.moving.H i x)) := by
    intro t ht
    rw [←EndHodge.action_torusOperator 0 _ hd ht]
    exact D.bracketMatrix_torus hi ht
  have ha := h.maps_step hd (EndHodge.action_det_ne hd) 0 hu
  rw [EndHodge.step_iff hd,endFiltration_zero] at ha
  change EndHodge.unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec u) ∈ _
  rwa [D.E.structureMatrix_complex]

theorem eq_zero_of_fixed_step (L : Block D.s) (hJ : IsAtom J) (he : L.image = D.idealCoordinates J)
    {v : Vec D.s} (hv : v ∈ L.image)
    (hh : (model P).Near i (fun y => v ∈ step D.moving.label (D.moving.H i y) 0)) : v = 0 := by
  let W := D.moving.variation
  letI := (model P).pathConnected_points
  let γ := PathConnectedSpace.somePath ((model P).point i) ((model P).point z)
  let T := W.transportChange γ
  have hT : T.l ∈ D.E.bracketGroup := ⟨T.det_left_ne_zero,D.transport_preserves_bracket γ⟩
  let e := D.movingLieEquiv ℂ
  let f := e.toLinearMap.comp (T.l.mulVecLin.comp e.symm.toLinearMap)
  have hf (u) : f (e u) = e (T.l.mulVec u) := by
    change e (T.l.mulVec (e.symm (e u))) = _
    rw [e.symm_apply_apply]
  have hb (u w) : f ⁅u,w⁆ = ⁅f u,f w⁆ := by
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨w,rfl⟩ := e.surjective w
    have hk (a b) : ⁅e a,e b⁆ = e (D.E.br ℂ a b) := (D.movingLieEquiv_br ℂ a b).symm
    rw [hk,hf,hf,hf,hk,hT.2]
  let F : D.movingLie ℂ →ₗ⁅ℂ⁆ D.movingLie ℂ := { toLinearMap := f, map_lie' := hb _ _ }
  let K := D.flatIdeal.comap F
  have hk (u) : e u ∈ K ↔ T.l.mulVec u ∈ D.invisible := by
    change f (e u) ∈ D.flatIdeal ↔ e (T.l.mulVec u) ∈ D.flatIdeal
    rw [hf]
  have ha : W.FlatFlagGerm i i (D.E.adjointMap ℂ v) :=
    (hh.and (W.openPatch i i (W.covers i))).mono fun _ h =>
      ad_parabolic_of_step_zero D h.2 h.1
  have hj : e v ∈ J := by rwa [he] at hv
  have hu : e v ∈ K := by
    apply (hk v).mpr
    apply (D.mem_flatIdeal_iff _).mpr
    rw [GroupRigidity.adjoint_conjugate D.E hT,Matrix.inv_eq_right_inv T.lv]
    exact (W.flatFlagGerm_along (smooth P) γ _).mp ha
  by_cases h : J ≤ K
  · let S := L.image.map T.l.mulVecLin
    have hS : S ≤ D.invisible := by
      rintro _ ⟨u,h',rfl⟩
      rw [he] at h'
      exact (hk u).mp (h h')
    have hQ (σ : ℂ ≃+* ℂ) (u : Vec D.s) (h' : u ∈ S) : σ ∘ u ∈ S := by
      obtain ⟨_,⟨w,rfl⟩,rfl⟩ := h'
      refine ⟨L.proj.sectionMap.mulVec (σ ∘ w),⟨σ ∘ w,rfl⟩,?_⟩
      have ht : T.l.map σ = T.l := by
        ext k j
        change σ (T.l k j) = T.l k j
        obtain ⟨q,hq⟩ := T.l_rat k j
        rw [←hq,map_ratCast]
      have hw : L.proj.sectionMap.mulVec (σ ∘ w) = σ ∘ L.proj.sectionMap.mulVec w := by
        funext j
        have hf' := (σ.toRingHom.map_mulVec L.proj.sectionMap w j).symm
        change (L.proj.sectionMap.map σ).mulVec (σ ∘ w) j = _ at hf'
        rwa [L.proj.rational_section] at hf'
      change T.l.mulVec _ = σ ∘ T.l.mulVec (L.proj.sectionMap.mulVec w)
      rw [hw]
      funext j
      have hf' := (σ.toRingHom.map_mulVec T.l (L.proj.sectionMap.mulVec w) j).symm
      change (T.l.map σ).mulVec (σ ∘ L.proj.sectionMap.mulVec w) j = _ at hf'
      rwa [ht] at hf'
    have hv' : T.l.mulVec v ∈ S := ⟨v,hv,rfl⟩
    rw [D.invisible_no_rational_subspace hQ hS,Submodule.mem_bot] at hv'
    exact T.flatEquiv.injective (hv'.trans (mulVec_zero T.l).symm)
  have ht : e v ∈ J ⊓ K := ⟨hj,hu⟩
  rw [(hJ.not_le_iff_disjoint.mp h).eq_bot,LieSubmodule.mem_bot] at ht
  exact e.injective (ht.trans (map_zero e).symm)

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
