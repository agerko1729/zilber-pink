import ZilberPink.JointDominanceDetection

/-!
# The monodromy actions on a Lie ideal

On either part of a decomposition into two adjoint
subsystems, the infinitesimal monodromy agrees with
the infinitesimal generic Hodge action and comes
entirely from that part of the original Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation.Subsystem

open EndHodge Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {A : ModelObj} {r s t : ℕ} {V : Variation A.M r} {z : A.X}
    {T : IntegralEmbedding (r*r) s} {U : IntegralEmbedding (r*r) t}
    (P : (V.based A.smooth z).endomorphisms.Subsystem T)

theorem Ad_loop (g : A.M.Loops z) :
    T.Ad (V.loopChange z g).l = (P.variation.loopChange z g).l := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  change T.Ad (V.transportChange γ).l = (P.variation.transportChange γ).l
  rw [← V.based_loop A.smooth z γ,P.Ad_transport]

theorem map_subgroupLie_le (K : Subgroup (A.M.Loops z)) :
    (V.subgroupLie z K).map T.ad ≤ P.variation.subgroupLie z K := by
  let G := matrixClosure (K.map (V.loopChange z))
  let H := matrixClosure (K.map (P.variation.loopChange z))
  have hG : RationalGroup G := rational_matrixClosure _
  have hH : RationalGroup H := rational_matrixClosure _
  have hle : G ⊆ V.algebraicMonodromy z := by
    have hk : K.map (V.loopChange z) ≤ V.monodromyGroup z := by rw [← V.loopChange_top z]; exact Subgroup.map_mono le_top
    exact matrixClosure_le _ (V.rational_algebraicMonodromy z) fun _ he => mem_matrixClosure _ (hk he)
  have h := (subspace_matrixSpace T.space).symm
  have hr := IntegralEmbedding.regularHom_Ad h hG (hle.trans (P.based_algebraicMonodromy_le_normalizer h))
  have hm : MapsTo T.Ad G H := by
    apply hH.mapsTo_frameClosure hr.regular
    · rintro _ ⟨e,_,rfl⟩
      exact e.det_left_ne_zero
    · exact fun _ ha => hr.det_ne hG ha
    rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
    rw [P.Ad_loop]
    exact mem_matrixClosure _ ⟨g,hg,rfl⟩
  rw [← T.fderiv_Ad]
  rintro _ ⟨X,hX,rfl⟩
  exact hr.maps_lie_of_mapsTo hm hX

theorem fullLie_of_monodromy_le (h : T.space ≤ V.monodromySpace z) :
    P.variation.FullMonodromyLie A.smooth z := by
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth A.smooth z
  refine P.full_monodromy_of_commute (subspace_matrixSpace T.space).symm (fun X hx => ?_)
  obtain ⟨Y,hy,hh⟩ := M.actions_eq X hx
  exact ⟨Y,hy,fun _ ht => hh _ ((pack_mem_lieSubspace _).mp (h ht))⟩

variable (Q : (V.based A.smooth z).endomorphisms.Subsystem U)
    (h : T.space ⊔ U.space = V.monodromySpace z) (hd : Disjoint T.space U.space)
include P Q h hd

theorem map_split_lie_eq :
    (matrixSpace T.space).map T.ad = lieSpace (P.variation.rational_algebraicMonodromy z) := by
  let W := matrixSpace T.space
  have hT : T.space = subspace W := (subspace_matrixSpace T.space).symm
  have hw : W ≤ lieSpace (V.rational_algebraicMonodromy z) := fun _ ht =>
    (pack_mem_lieSubspace _).mp (h.le (Submodule.mem_sup_left ht))
  refine le_antisymm ((Submodule.map_mono hw).trans (P.based_map_monodromy_lie_le hT)) ?_
  apply (P.variation.lie_algebraicMonodromy_le A.smooth z).trans
  rw [← P.based_map_generic_lie hT]
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨Y,hY,hc⟩ := D.actions_eq X hX
  have he := IntegralEmbedding.ad_eq_zero_of_commute hT (fun Z hz => hc Z (hw hz))
  rw [map_sub,sub_eq_zero] at he
  have hv : pack Y ∈ T.space ⊔ U.space := h.ge ((pack_mem_lieSubspace _).mpr hY)
  obtain ⟨a,ha,b,hb,he'⟩ := Submodule.mem_sup.mp hv
  have hb' : unpack b ∈ matrixSpace U.space := by change pack (unpack b) ∈ U.space; rwa [pack_unpack]
  have hz := IntegralEmbedding.ad_eq_zero_of_commute hT (fun Z hZ => (P.commutes_of_split Q h hd hZ hb').symm)
  have hh : unpack a + unpack b = Y := (congrArg unpack he').trans (unpack_pack Y)
  refine ⟨unpack a,hT.le ha,?_⟩
  rw [he,← hh,map_add,hz,add_zero]

theorem monodromyDimension_of_split : P.variation.monodromyDimension z = s := by
  let L := T.ad.comp T.basisMap
  have hi : Function.Injective L := fun u v he => P.bracket_injective_of_split Q h hd (by
    simpa only [T.bracketMatrix_mulVec,L,LinearMap.comp_apply] using congrArg pack he)
  have hr : L.range = lieSpace (P.variation.rational_algebraicMonodromy z) := by
    rw [show L = T.ad.comp T.basisMap from rfl,LinearMap.range_comp,IntegralEmbedding.basisMap_range
      (subspace_matrixSpace T.space).symm,P.map_split_lie_eq Q h hd]
  rw [monodromyDimension,← hr,LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]

theorem subgroupLie_full_of_split (K : Subgroup (A.M.Loops z)) (hk : matrixSpace T.space ≤ V.subgroupLie z K) :
    P.variation.subgroupLie z K = lieSpace (P.variation.rational_algebraicMonodromy z) := by
  refine le_antisymm (P.variation.subgroupLie_le z K) ?_
  rw [← P.map_split_lie_eq Q h hd]
  exact (Submodule.map_mono hk).trans (P.map_subgroupLie_le K)

end
end ZilberPink.Coordinates.Variation.Subsystem
