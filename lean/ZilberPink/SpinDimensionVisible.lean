import ZilberPink.SpinDimensionIdeals
import ZilberPink.AANLoopChange

/-! No nonzero flat vector in the moving system stays in the middle step when all ideals are rational. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Matrix Module Coordinates Set Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
  (D : V.MonodromySplit A.smooth z) (J : LieIdeal ℂ (D.movingLie ℂ))
variable {i x : A.X}

private theorem ad_parabolic_of_step_zero (hi : x ∈ D.moving.variation.patch i) {u : Vec D.s}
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

theorem eq_zero_of_fixed_step (h : TernaryIdeals D) {v : Vec D.s}
    (hv : A.M.Near i (fun y => v ∈ step D.moving.label (D.moving.H i y) 0)) : v = 0 := by
  let W := D.moving.variation
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point i) (A.M.point z)
  let T := W.transportChange γ
  have hT : T.l ∈ D.E.bracketGroup := ⟨T.det_left_ne_zero,D.transport_preserves_bracket γ⟩
  have ha : W.FlatFlagGerm i i (D.E.adjointMap ℂ v) :=
    (hv.and (W.openPatch i i (W.covers i))).mono fun _ ht =>
      ad_parabolic_of_step_zero D ht.2 ht.1
  have hu : T.l.mulVec v ∈ D.invisible := by
    apply (D.mem_flatIdeal_iff _).mpr
    rw [GroupRigidity.adjoint_conjugate D.E hT,Matrix.inv_eq_right_inv T.lv]
    exact (W.flatFlagGerm_along A.smooth γ _).mp ha
  rw [D.invisible_eq_bot_iff.mpr h.visible,Submodule.mem_bot] at hu
  exact T.flatEquiv.injective (hu.trans (mulVec_zero T.l).symm)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
