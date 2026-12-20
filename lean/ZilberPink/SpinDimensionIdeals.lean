import ZilberPink.PermutedBlocksProject
import ZilberPink.GaugeRigidityCriterion
import ZilberPink.SpinDimensionDefs

/-! Rational ternary ideals and their Hodge-stable projections on arbitrary smooth models. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Matrix Module Coordinates Set Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
  (D : V.MonodromySplit A.smooth z) (J : LieIdeal ℂ (D.movingLie ℂ))
variable {i x : A.X}

def TernaryIdeals : Prop :=
  ∀ I : LieIdeal ℂ (D.movingLie ℂ), IsAtom I →
    finrank ℂ (D.idealCoordinates I) = 3 ∧ Permuted.Defined (D.idealCoordinates I)

theorem TernaryIdeals.visible {D : V.MonodromySplit A.smooth z} (h : TernaryIdeals D) :
    D.flatIdeal = ⊥ := D.flatIdeal_eq_bot_of_rational_factors fun I hI => (h I hI).2

theorem torus_bracket (hi : x ∈ D.moving.variation.patch i) {t : ℂ} (ht : t ≠ 0) :
    torusOperator 0 D.moving.label (D.moving.H i x) t ∈ D.E.bracketGroup := by
  let A := torusOperator 0 D.moving.label (D.moving.H i x) t
  have hB := D.moving.basis i x hi
  have ha : A.det ≠ 0 := torus_invertible _ _ _ hB (torusOperator_mem _ _ _ hB ht)
  have hA : D.E.bracketMatrix * A = EndHodge.action A * D.E.bracketMatrix := D.bracketMatrix_torus hi ht
  have he (v : Vec D.s) : D.E.adjointMap ℂ (A.mulVec v) = A * D.E.adjointMap ℂ v * A⁻¹ := by
    change EndHodge.unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec (A.mulVec v)) =
      A * EndHodge.unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec v) * A⁻¹
    rw [D.E.structureMatrix_complex,mulVec_mulVec,hA,←mulVec_mulVec,EndHodge.action,EndHodge.unpack_mulVec]
  refine ⟨ha,fun u v => ?_⟩
  change A.mulVec _ = D.E.br ℂ (A.mulVec u) (A.mulVec v)
  rw [← D.E.adjoint_mulVec,← D.E.adjoint_mulVec,he,mulVec_mulVec,mulVec_mulVec,
    mul_assoc,A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ha),mul_one]

theorem preserves_ideal (hJ : IsAtom J) (hi : x ∈ D.moving.variation.patch i) {t : ℂ} (ht : t ≠ 0) :
    MapsTo (torusOperator 0 D.moving.label (D.moving.H i x) t).mulVec
      (D.idealCoordinates J) (D.idealCoordinates J) := by
  let f := torusOperator 0 D.moving.label (D.moving.H i x)
  let S : Set ℂ := {0}ᶜ
  have hn : ∀ u ∈ S, u ≠ 0 := fun _ h => h
  have hf : ContinuousOn f S := continuousOn_pi.mpr fun j =>
    continuousOn_pi.mpr (torusOperator_continuousOn _ _ _ hn j)
  have hc : IsPreconnected S := (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  have hs : f '' S ⊆ D.E.bracketGroup := by
    rintro _ ⟨u,hu,rfl⟩
    exact torus_bracket D hi hu
  exact FrickeIdeal.preserves_on_connected D J hJ (hc.image f hf) hs
    ⟨1,one_ne_zero,torusOperator_one _ _ _ (D.moving.basis i x hi)⟩ ⟨t,ht,rfl⟩

theorem preserves_complement (hJ : IsAtom J) (hi : x ∈ D.moving.variation.patch i) {t : ℂ} (ht : t ≠ 0) :
    MapsTo (torusOperator 0 D.moving.label (D.moving.H i x) t).mulVec
      (D.idealCoordinates J.killingCompl) (D.idealCoordinates J.killingCompl) := by
  let A := torusOperator 0 D.moving.label (D.moving.H i x) t
  have hA := torus_bracket D hi ht
  have hB := D.moving.basis i x hi
  intro v hv
  apply J.mem_killingCompl.mpr
  intro w hw
  obtain ⟨u,rfl⟩ := (D.movingLieEquiv ℂ).surjective w
  have hu := preserves_ideal D J hJ hi (inv_ne_zero ht) hw
  rw [←torusOperator_inverse _ _ hB ht] at hu
  have hh := GroupRigidity.killing_invariant D hA (A⁻¹.mulVec u) v
  change D.E.killing ℂ (A.mulVec (A⁻¹.mulVec u)) (A.mulVec v) = _ at hh
  rw [mulVec_mulVec,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.1),one_mulVec] at hh
  change killingForm ℂ (D.movingLie ℂ) (D.movingLieEquiv ℂ u) (D.movingLieEquiv ℂ (A.mulVec v)) = 0
  rw [← D.killing_eq,hh,D.killing_eq]
  exact J.mem_killingCompl.mp hv _ hu

theorem ideal_sup_complement : D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl = ⊤ := by
  haveI := D.isKilling_movingLie ℂ
  let f := D.movingLieEquiv ℂ
  have hc : IsCompl J.toSubmodule J.killingCompl.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr J.isCompl_killingCompl
  have hm (K : LieIdeal ℂ (D.movingLie ℂ)) : D.idealCoordinates K = K.toSubmodule.map f.symm.toLinearMap :=
    Submodule.comap_equiv_eq_map_symm _ _
  rw [hm,hm,← Submodule.map_sup,hc.sup_eq_top,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr f.symm.surjective

theorem block_projection (L : Permuted.Block D.s) (hJ : IsAtom J) (he : L.image = D.idealCoordinates J)
    (hk : ∀ u ∈ D.idealCoordinates J.killingCompl, L.proj.q.mulVec u = 0)
    (hi : x ∈ D.moving.variation.patch i) :
    WeightZeroMap (L.proj.sectionMap * L.proj.q) D.moving.label (D.moving.H i x)
      D.moving.label (D.moving.H i x) := by
  let F := L.proj.sectionMap * L.proj.q
  have hu {u : Vec D.s} (h : u ∈ D.idealCoordinates J) : F.mulVec u = u := by
    rw [←he] at h
    obtain ⟨v,rfl⟩ := h
    change F.mulVec (L.proj.sectionMap.mulVec v) = _
    rw [mulVec_mulVec,show F * L.proj.sectionMap = L.proj.sectionMap by
      simp only [F,Matrix.mul_assoc,L.proj.right_inv,Matrix.mul_one]]
    rfl
  have hv {v : Vec D.s} (h : v ∈ D.idealCoordinates J.killingCompl) : F.mulVec v = 0 := by
    rw [show F = _ from rfl,←mulVec_mulVec,hk v h,mulVec_zero]
  intro t ht
  let A := torusOperator 0 D.moving.label (D.moving.H i x) t
  change F * A = A * F
  refine Matrix.ext_iff_mulVec.mpr fun y => ?_
  have hy : y ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
    rw [ideal_sup_complement D J]; exact Submodule.mem_top
  obtain ⟨u,hu',v,hv',rfl⟩ := Submodule.mem_sup.mp hy
  rw [←mulVec_mulVec _ F A,←mulVec_mulVec _ A F,mulVec_add A,mulVec_add F,mulVec_add F,
    hu hu',hv hv',add_zero,hu (preserves_ideal D J hJ hi ht hu'),
    hv (preserves_complement D J hJ hi ht hv'),add_zero]

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
