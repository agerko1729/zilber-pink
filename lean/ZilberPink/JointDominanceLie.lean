import ZilberPink.JointDominanceCommutator

/-!
# Intersecting normal monodromy subgroups

In the monodromy of a polarized variation, the Lie algebra
of the closure of the image of an intersection of two normal
subgroups equals the intersection of the Lie algebras.
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge Set
open scoped ComplexOrder
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)
    {K J : Subgroup (A.M.Loops z)}

theorem subgroupLie_mono (h : K ≤ J) : V.subgroupLie z K ≤ V.subgroupLie z J :=
  lieSpace_mono _ _ (matrixClosure_le _ (rational_matrixClosure _) fun _ he => mem_matrixClosure _ (Subgroup.map_mono h he))

theorem finiteOn_iff_subgroupLie (K : Subgroup (A.M.Loops z)) :
    V.FiniteOn z K ↔ V.subgroupLie z K = ⊥ := by
  let Γ := K.map (V.loopChange z)
  let H := rational_matrixClosure Γ
  let S := RationalChange.l '' (Γ : Set (RationalChange r))
  have he : S = V.piMatrices (A.M.point z) '' (K : Set (A.M.Loops z)) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,(V.loopChange_left z g).symm⟩
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨_,⟨g,hg,rfl⟩,V.loopChange_left z g⟩
  unfold FiniteOn
  rw [← he]
  constructor
  · intro hf
    have hc : (matrixClosure Γ).Finite := by
      have hd : ∀ T ∈ S, T.det ≠ 0 := by rintro _ ⟨e,_,rfl⟩; exact e.det_left_ne_zero
      have h : (id '' frameClosure S).Finite := by
        rw [image_frameClosure_of_finite hd (F := id) FrameRegular.entry (by rwa [image_id]),image_id]
        exact hf
      rwa [image_id] at h
    apply bot_unique
    intro X hX
    have h : X ∈ V.monodromyCentralizer z := fun T _ =>
      (H.finite_conjugate_orbit_iff.mp (hc.image _) X hX : Commute X T).symm
    exact Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z A.smooth (A.M.fixedPart A.smooth)) X
      (V.subgroupLie_le z K hX) h
  intro h
  have hc : (id '' matrixClosure Γ).Finite := by
    apply H.finite_image_of_exp
    intro T _ X hX
    have hx : X = 0 := h.le hX
    rw [hx,NormedSpace.exp_zero,mul_one]
  rw [image_id] at hc
  exact hc.subset fun _ ⟨e,he,he'⟩ => he' ▸ mem_matrixClosure _ he

variable (K J) [K.Normal] [J.Normal]

theorem subgroupLie_inf : V.subgroupLie z (K ⊓ J) = V.subgroupLie z K ⊓ V.subgroupLie z J := by
  let U := V.subgroupLie z K ⊓ V.subgroupLie z J
  let T := V.subgroupLie z (K ⊓ J)
  let L := lieSpace (V.rational_algebraicMonodromy z)
  have hT : T ≤ U := le_inf (V.subgroupLie_mono z inf_le_left) (V.subgroupLie_mono z inf_le_right)
  have hU : U ≤ L := inf_le_left.trans (V.subgroupLie_le z K)
  have hr : ∀ X ∈ U, ∀ Y ∈ U, X * Y - Y * X ∈ T := by
    intro X hx Y hy
    apply mixed_bracket_mem_matrixClosure _ hx hy
    rintro _ ⟨x,hx',rfl⟩ _ ⟨y,hy',rfl⟩
    have ha : x*y*x⁻¹*y⁻¹ ∈ K := by
      simpa only [mul_assoc] using K.mul_mem hx' (Subgroup.Normal.conj_mem (inferInstance : K.Normal) _ (K.inv_mem hx') y)
    have hb : x*y*x⁻¹*y⁻¹ ∈ J :=
      J.mul_mem (Subgroup.Normal.conj_mem (inferInstance : J.Normal) y hy' x) (J.inv_mem hy')
    exact ⟨_,⟨ha,hb⟩,by simp only [map_mul,_root_.map_inv]⟩
  obtain ⟨s,E,he,⟨D⟩⟩ := V.exists_subgroupSubsystem z (K ⊓ J)
  obtain ⟨P⟩ := V.exists_monodromySplit_smooth A.smooth z
  have hle : E.space ≤ P.E.space := by rw [he,P.monodromy]; exact fun _ hv => hU (hT hv)
  obtain ⟨t,F,_,hd,hu,⟨B⟩⟩ := D.exists_complement P.moving z (fun _ => rfl) hle
  let W := U ⊓ matrixSpace F.space
  have hj : ∀ X ∈ L, ∀ Y ∈ W, X*Y-Y*X ∈ W := fun X hX Y hY =>
    ⟨⟨V.subgroupLie_bracket z K hX hY.1.1, V.subgroupLie_bracket z J hX hY.1.2⟩,
      B.based_monodromy_bracket_mem (subspace_matrixSpace F.space).symm hX hY.2⟩
  have hb : ∀ X ∈ W, ∀ Y ∈ W, Commute X Y := by
    intro X hX Y hY
    have hv : pack (X*Y-Y*X) ∈ E.space := by rw [he,mem_subspace,unpack_pack]; exact hr X hX.1 Y hY.1
    have hz := Submodule.disjoint_def.mp hd _ hv (hj X (hU hX.1) Y hY).2
    apply sub_eq_zero.mp
    rw [← unpack_pack (X*Y-Y*X),hz]
    rfl
  have hzero : ∀ X ∈ W, X = 0 := by
    intro X hX
    apply Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z A.smooth (A.M.fixedPart A.smooth)) X (hU hX.1)
    intro Y hY
    exact commutes_of_abelian_ideal (weil_posDef (V.polarized z z (V.covers z)))
      (fun _ h => V.exists_lie_monodromy_adjoint (V.normalMonodromy_smooth A.smooth z) h)
      (inf_le_left.trans hU) hj hb hY hX
  refine le_antisymm hT fun X hx => ?_
  have hh : pack X ∈ E.space ⊔ F.space := by
    rw [hu,P.monodromy]
    exact (pack_mem_lieSubspace _).mpr (hU hx)
  obtain ⟨a,ha,b,hb',hw⟩ := Submodule.mem_sup.mp hh
  have hp : unpack a + unpack b = X := (congrArg unpack hw).trans (unpack_pack X)
  have ha' : unpack a ∈ T := he.le ha
  have hb'' : unpack b ∈ W := by
    refine ⟨?_,?_⟩
    · rw [eq_sub_iff_add_eq'.mpr hp]
      exact U.sub_mem hx (hT ha')
    change pack (unpack b) ∈ F.space
    rwa [pack_unpack]
  rw [← hp,hzero _ hb'',add_zero]
  exact ha'

theorem finiteOn_inter_iff : V.FiniteOn z (K ⊓ J) ↔ Disjoint (V.subgroupLie z K) (V.subgroupLie z J) := by
  rw [finiteOn_iff_subgroupLie,subgroupLie_inf,disjoint_iff]

end
end ZilberPink.Coordinates.Variation
