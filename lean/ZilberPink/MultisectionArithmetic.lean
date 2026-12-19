import ZilberPink.MultisectionHodge
import ZilberPink.HorizontalCoverMap

/-!
# Arithmetic Hodge realization via a dominant map

A finite monodromy image of the kernel is enough when
the target is stable over the algebraic numbers. The
comparison uses the original source with the identity
cover. It can also be kept on a faithful spread.
-/

namespace ZilberPink.Coordinates

open Set Function Topology
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    {r : ℕ} {V : Variation A.M r} {z : A.X} (E : V.MonodromySplit A.smooth z)

theorem Variation.MonodromySplit.realization_of_inclusion (hb : B.M.StableOverAlgebraics)
    (W : WeightedVariation B.M 0) (h : (W.V.pullback hf).LoopInclusion E.moving.variation z)
    (P : (B : ModelObj) → WeightedVariation B.M 0 → Prop) (hp : P B W) :
    ∃ R : V.MovingLoopRealization A.smooth, R.C = A ∧ R.B = B ∧ P R.B R.W := by
  have hc : IsCoveringMap A.M.regular_id.onPoints := by
    apply PathCover.covering_clopen
    · exact IsEmbedding.id
    change IsClopen (range id)
    rw [range_id]
    exact isClopen_univ
  obtain ⟨J,hJ⟩ := h.loopMap
  have ht : (W.V.pullback hf).LoopMap (E.moving.variation.pullback A.M.regular_id) z J := by
    intro γ
    rw [hJ γ,E.moving.variation.pullback_transportChange]
    have he : A.M.regular_id.onPath γ = γ := Path.ext rfl
    rw [he]
    rfl
  let R : V.MovingLoopRealization A.smooth :=
    ⟨A,id,A.M.regular_id,hc,surjective_id,fun t => finite_singleton t,z,E,B,hb,W,f,hf,J,ht⟩
  exact ⟨R,rfl,rfl,hp⟩

theorem Variation.FiniteKernelImage.exists_realization (h : V.FiniteKernelImage hf z)
    (hb : B.M.StableOverAlgebraics) (hd : DenseRange f) :
    ∃ R : V.MovingLoopRealization A.smooth, R.C = A ∧ R.B = B := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨W,hW⟩ := (D.finiteKernel_iff_hodge hf hd).mp h
  obtain ⟨R,he,hR,_⟩ := D.realization_of_inclusion hf hb W hW (fun _ _ => True) trivial
  exact ⟨R,he,hR⟩

theorem ModelObj.exists_dominant_spread (hb : B.M.StableOverAlgebraics) (hd : DenseRange f)
    (h : Nonempty (FaithfulSpread A z)) :
    ∃ D : FaithfulSpread A z, ∀ (r : ℕ) (V : Variation A.M r) (E : V.MonodromySplit A.smooth z),
      V.FiniteKernelImage hf z → ∃ W : WeightedVariation D.S.M 0,
        (W.V.pullback D.regular_i).LoopInclusion E.moving.variation z ∧
        (W.V.pullback D.regular_i).LocalHodgeRepresentation E.moving.variation := by
  obtain ⟨D,g,hg,he⟩ := A.exists_faithful_spread_map B hf hb z h
  refine ⟨D,fun _ V E hv => ?_⟩
  obtain ⟨W,hW⟩ := (E.finiteKernel_iff_hodge hf hd).mp hv
  have hi : ((W.V.pullback hg).pullback D.regular_i).LoopInclusion E.moving.variation z := by
    subst f
    exact hW
  obtain ⟨J,hJ⟩ := hi.loopMap
  exact ⟨WeightedVariation.pullback hg W,hi,E.representation_of_loopMap hJ W.weight⟩

end
end ZilberPink.Coordinates
