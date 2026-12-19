import ZilberPink.MultisectionIdeal
import ZilberPink.LieNormalizer

/-!
# The Hodge subsystem of a normal monodromy subgroup

The Lie algebra of the closure of a normal subgroup of the
loop image is an ideal. The generic Hodge Lie algebra acts
on this ideal through the monodromy Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge Set
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X) (K : Subgroup (A.M.Loops z))

def subgroupLie : Submodule ℂ (Mat r) := lieSpace (rational_matrixClosure (K.map (V.loopChange z)))

theorem subgroupLie_le : V.subgroupLie z K ≤ lieSpace (V.rational_algebraicMonodromy z) := by
  have hle : K.map (V.loopChange z) ≤ V.monodromyGroup z := by rw [← V.loopChange_top z]; exact Subgroup.map_mono le_top
  exact lieSpace_mono _ _ (matrixClosure_le _ (V.rational_algebraicMonodromy z) fun _ he => mem_matrixClosure _ (hle he))

variable [K.Normal]

theorem normalizes_subgroupClosure :
    V.algebraicMonodromy z ⊆ groupNormalizer (matrixClosure (K.map (V.loopChange z))) := by
  let Γ := K.map (V.loopChange z)
  apply matrixClosure_le _ (rational_matrixClosure Γ).rational_groupNormalizer
  intro e he
  rw [← V.loopChange_top z] at he
  obtain ⟨g,_,rfl⟩ := he
  apply mem_groupNormalizer_matrixClosure Γ (V.loopChange z g).det_left_ne_zero
  rintro _ ⟨t,ht,rfl⟩
  have hm : V.loopChange z (g*t*g⁻¹) ∈ Γ :=
    ⟨_,Subgroup.Normal.conj_mem (inferInstance : K.Normal) t ht g,rfl⟩
  simpa only [map_mul,_root_.map_inv,RationalChange.mul_l,RationalChange.inv_l,Matrix.inv_eq_right_inv (V.loopChange z g).lv]
    using mem_matrixClosure Γ hm

theorem subgroupLie_bracket {X Y : Mat r} (hX : X ∈ lie (V.algebraicMonodromy z)) (hY : Y ∈ V.subgroupLie z K) :
    X * Y - Y * X ∈ V.subgroupLie z K :=
  (rational_matrixClosure _).bracket_mem_of_normalizes (V.normalizes_subgroupClosure z K) hX hY

theorem exists_subgroupSubsystem :
    ∃ (s : ℕ) (E : IntegralEmbedding (r*r) s), E.space = subspace (V.subgroupLie z K) ∧
      Nonempty ((V.based A.smooth z).endomorphisms.Subsystem E) := by
  let H := rational_matrixClosure (K.map (V.loopChange z))
  have hr : RationalSpace (V.subgroupLie z K) := fun σ _ hv => H.map_mem_lie σ hv
  have hg : V.genericGroup z ⊆ normalizer (V.subgroupLie z K) := by
    letI := A.M.pathConnected_points
    obtain ⟨u, _, hm⟩ := (V.group_isGreatest (whole A.X)).1
    let γ := PathConnectedSpace.somePath (A.M.point u) (A.M.point z)
    let B := V.transportedFrame γ
    have he : V.genericGroup z = pointGroup V.weight V.label B.val :=
      (V.genericGroup_eq_transport A.smooth hm γ).trans
        ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
    obtain ⟨D⟩ := V.exists_monodromySplit A.smooth z (A.M.fixedPart A.smooth)
    rw [he]
    apply (rational_normalizer hr).pointGroup_subset_of_lie B.property
    intro X hX
    apply lie_normalizer_iff.mpr
    intro Y hY
    have hx : X ∈ lie (V.genericGroup z) := by rw [he]; exact hX
    obtain ⟨T,hT,hc⟩ := D.actions_eq X hx
    have h := (hc _ (V.subgroupLie_le z K hY)).eq
    rw [sub_mul,mul_sub] at h
    have heq : X * Y - Y * X = T * Y - Y * T := by
      rw [sub_eq_sub_iff_add_eq_add] at h ⊢
      simpa only [add_comm] using h
    rw [heq]
    exact V.subgroupLie_bracket z K hT hY
  refine V.exists_matrixSubsystem A.smooth z _ hr (fun _ ht => (hg ht).2) ?_
  intro e he T hT
  change e.l * T * e.v ∈ V.subgroupLie z K
  rw [← Matrix.inv_eq_right_inv e.lv]
  exact (H.groupNormalizer_le (V.normalizes_subgroupClosure z K (mem_matrixClosure _ he))).2 _ hT

end
end ZilberPink.Coordinates.Variation
