import ZilberPink.PermutedBlocksRank

/-!
# Changes of marking in the moving adjoint system preserve the bracket
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

theorem transition_bracket {i j x : Space P}
    (hi : x ∈ D.moving.variation.patch i) (hj : x ∈ D.moving.variation.patch j) :
    (D.moving.variation.transition hi hj).l ∈ D.E.bracketGroup := by
  let W := V.based (smooth P) z
  let R := W.transition hi hj
  let A := D.moving.variation.transition hi hj
  have hb : D.E.bracketMatrix * A.l = EndHodge.action A.l * D.E.bracketMatrix := by
    apply IntegralEmbedding.bracketMatrix_intertwine D.monodromy
      (fun _ ha _ hb => (V.rational_algebraicMonodromy z).commutator_mem_lie ha hb)
      R.det_left_ne_zero A.det_left_ne_zero
    rw [← W.endomorphism_change hi hj]
    exact D.moving.intertwine_change hi hj
  have he (v : Vec D.s) :
      D.E.adjointMap ℂ (A.l.mulVec v) = A.l * D.E.adjointMap ℂ v * A.v := by
    change EndHodge.unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec (A.l.mulVec v)) =
      A.l * EndHodge.unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec v) * A.v
    rw [D.E.structureMatrix_complex,Matrix.mulVec_mulVec,hb,←Matrix.mulVec_mulVec,
      EndHodge.action,EndHodge.unpack_mulVec,Matrix.inv_eq_right_inv A.lv]
  refine ⟨A.det_left_ne_zero,fun u v => ?_⟩
  change A.l.mulVec _ = D.E.br ℂ (A.l.mulVec u) (A.l.mulVec v)
  rw [← D.E.adjoint_mulVec,← D.E.adjoint_mulVec,he,mulVec_mulVec,mulVec_mulVec,mul_assoc,A.vl,mul_one]

theorem exchange (K : LieIdeal ℂ (D.movingLie ℂ)) {R : RationalChange D.s}
    (ht : R.l ∈ D.E.bracketGroup) (he : finrank ℂ (D.idealCoordinates J) = finrank ℂ (D.idealCoordinates K))
    (hj : MapsTo R.l.mulVec (D.idealCoordinates J) (D.idealCoordinates K)) :
    MapsTo R.l.mulVec (D.idealCoordinates J.killingCompl) (D.idealCoordinates K.killingCompl) := by
  have hm : (D.idealCoordinates J).map R.flatEquiv.toLinearMap = D.idealCoordinates K :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr hj)
      ((R.flatEquiv.finrank_map_eq _).trans he)
  intro v hv
  apply K.mem_killingCompl.mpr
  intro w hw
  obtain ⟨u,rfl⟩ := (D.movingLieEquiv ℂ).surjective w
  have hu : u ∈ D.idealCoordinates K := hw
  rw [← hm] at hu
  obtain ⟨y,hy,rfl⟩ := hu
  change killingForm ℂ (D.movingLie ℂ) (D.movingLieEquiv ℂ (R.l.mulVec y))
    (D.movingLieEquiv ℂ (R.l.mulVec v)) = 0
  rw [← D.killing_eq,GroupRigidity.killing_invariant D ht,D.killing_eq]
  exact J.mem_killingCompl.mp hv _ hy

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
