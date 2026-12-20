import ZilberPink.GaugeRigidityCriterion
import ZilberPink.ExtensionGeometryMarked
import ZilberPink.WeilHarmonicGrade
import ZilberPink.TRGenericGroup

/-!
# Detecting the invisible ideal at a single fiber

A Lie ideal contained in type (0,0) stays of type (0,0)
on a neighborhood. The grading there is inner, so maps
the ideal into itself. Its image has zero projection to
the middle piece, whose projector stays injective on the
ideal. Thus the grading vanishes on the ideal.
-/

namespace ZilberPink.Coordinates

open Matrix Set PuncturedLine
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r}

private theorem parts_grade_zero (hb : B.det ≠ 0) : parts a B 0 * grade 0 a B = 0 := by
  apply WeilHarmonic.matrix_eq_of_piece (a := a) hb
  intro p v hv
  rw [← mulVec_mulVec,grade_piece 0 hb hv,mulVec_smul,parts_piece hb hv,zero_mulVec]
  by_cases he : 0 = p
  · subst p; simp
  simp only [if_neg he,smul_zero]

namespace Variation.MonodromySplit

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem near_grade_inner :
    M.Near z (fun y => (D.moving.variation.H z y).det ≠ 0 ∧ ∃ v,
      D.E.adjointMap ℂ v = grade 0 D.moving.variation.label (D.moving.variation.H z y)) := by
  let W := D.moving.variation
  refine ProjectiveModel.Near.mono (W.exists_genericGroup_near hs (W.openPatch z z (W.covers z))).1 ?_
  intro y hy
  obtain ⟨h,hg⟩ := hy (mem_univ y)
  have hb := (W.polarized z y h).basis
  refine ⟨hb,?_⟩
  change grade 0 W.label (W.H z y) ∈ (D.E.adjointMap ℂ).range
  rw [D.adjointMap_range,D.fullLie]
  exact lieSpace_mono (W.markedGroup_rational h) (W.rational_genericGroup hs z) hg (grade_mem_lie _ _ _ hb)

theorem le_flatIdeal_iff (J : LieIdeal ℂ (D.movingLie ℂ)) :
    J ≤ D.flatIdeal ↔ ∀ x : Vec D.s, D.movingLieEquiv ℂ x ∈ J →
      x ∈ piece D.moving.variation.label (D.moving.variation.H z z) 0 := by
  refine ⟨fun h x hx => D.flatIdeal_piece_zero (h hx),?_⟩
  intro hj
  let W := D.moving.variation
  let K := fun y => parts W.label (W.H z y) 0
  have hp : M.Near z (HorizontalExtension.PlotHodgeAt M W.weight W.label (W.Q z) (W.H z)) := by
    apply (W.openPatch z z (W.covers z)).mono
    intro y hy
    refine ⟨W.polarized z y hy,fun d f hf he => ?_⟩
    exact W.transversality z d f hf (hf.eventually_of_near (he.symm ▸ W.openPatch z y hy))
  have hc : ContinuousAt (K ∘ M.value) (M.point z) :=
    continuousAt_pi.mp (HorizontalExtension.continuous_parts hs hp) 0
  let L := fun y => K y - K z + 1
  have hl : ContinuousAt (fun t => (L (M.value t)).det) (M.point z) :=
    continuous_id.matrix_det.continuousAt.comp ((hc.sub continuousAt_const).add continuousAt_const)
  have hn : M.Near z (fun y => (L y).det ≠ 0) := (M.eventually_point_iff z _).mp
    (hl.eventually_ne (by simp [L]))
  intro u hu
  obtain ⟨x,rfl⟩ := (D.movingLieEquiv ℂ).surjective u
  apply (D.mem_flatIdeal_iff x).mpr
  refine (hn.and D.near_grade_inner).mono ?_
  rintro y ⟨hd,hb,v,hv⟩
  have hm : D.movingLieEquiv ℂ (D.E.br ℂ v x) ∈ J := by
    rw [D.movingLieEquiv_br]
    exact J.lie_mem hu
  let b := D.E.br ℂ v x
  have he : (K z).mulVec b = b := (parts_piece (W.polarized z z (W.covers z)).basis (hj _ hm) 0).trans (if_pos rfl)
  have hy : (K y).mulVec b = 0 := by
    change (parts W.label (W.H z y) 0).mulVec (D.E.br ℂ v x) = 0
    rw [← D.E.adjoint_mulVec ℂ,hv,mulVec_mulVec,parts_grade_zero hb,zero_mulVec]
  have hk : (L y).mulVec b = 0 := by
    unfold L
    rw [add_mulVec,sub_mulVec,one_mulVec,he,hy,sub_add_cancel]
  have hf : D.E.br ℂ v x = 0 := by
    simpa only [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec,mulVec_zero]
      using congrArg (L y)⁻¹.mulVec hk
  apply EndHodge.parabolic_of_commute_grade (w := 0) hb
  have ht := D.E.adjoint_br ℂ D.moving_br_matrix v x
  rw [hf,map_zero,hv] at ht
  exact (sub_eq_zero.mp ht.symm).symm

/-- No simple factor is concentrated entirely in type (0,0)
at the indicated reference point. -/
def VisibleFactors : Prop := ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
  ∃ x : Vec D.s, D.movingLieEquiv ℂ x ∈ J ∧
    x ∉ piece D.moving.variation.label (D.moving.variation.H z z) 0

theorem flatIdeal_eq_bot_iff_visible : D.flatIdeal = ⊥ ↔ D.VisibleFactors := by
  refine ⟨?_,D.flatIdeal_eq_bot_of_visible_factors⟩
  intro h J hJ
  by_contra! hn
  exact hJ.ne_bot (bot_unique (h ▸ (D.le_flatIdeal_iff J).mpr hn))

end Variation.MonodromySplit
end
end ZilberPink.Coordinates
namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates AffineLine

theorem Presents.rigidAt_iff_visible {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} {D : V.MonodromySplit (smooth P) z} {a : Fin D.s → ℤ} {A : Data D.s}
    (h : Presents D a A) : RigidAt a A (coord z) ↔ D.VisibleFactors :=
  h.rigidAt_iff.trans D.flatIdeal_eq_bot_iff_visible

end ZilberPink.Fuchsian.FilteredLine
