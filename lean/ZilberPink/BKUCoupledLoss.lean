import ZilberPink.BKUCoupledCoordinates
import ZilberPink.BKUDualGraph
import ZilberPink.BKUCrossRank
import ZilberPink.BKUAnchorCentralizerRank
import ZilberPink.MXBlock

/-!
# Bounding the whole orbit loss by the shared monodromy directions

The ambient Lie directions are accounted for by the point
Lie algebra together with algebraic monodromy. The point
and the joint monodromy already contribute on the piece.
-/

namespace ZilberPink.Coordinates.Variation

open CoupledLie HodgeSum Set
noncomputable section

variable {A B : ModelObj} {r s m n : ℕ} (V : Variation A.M r) (W : Variation B.M s)
    (hw : W.weight = V.weight) {Y : Subvariety (A.product B).X}
    (S : SmoothPiece (A.product B) Y) (t : S.B.X)

theorem coupled_loss
    (h : DualLie.ProperGraph (lieSpace (V.rational_algebraicMonodromy (S.val t).fst))
      (lieSpace (W.rational_algebraicMonodromy (S.val t).snd))
      (lieSpace (((V.productSum W hw).pullback S.regular).rational_algebraicMonodromy t)))
    {E : IntegralEmbedding (r*r) m} {F : IntegralEmbedding (s*s) n}
    (he : E.space = V.monodromySpace (S.val t).fst) (hf : F.space = W.monodromySpace (S.val t).snd)
    (P : CoupledLie.Complement (axis (relate E F
      (lieSpace (((V.productSum W hw).pullback S.regular).rational_algebraicMonodromy t))))) :
    (V.productSum W hw).data.a (whole (A.product B).X) - (V.productSum W hw).data.a Y ≤
      Filtered.rank (parabolicSpace W.label (W.H (S.val t).snd (S.val t).snd)) (part F P.val) := by
  let U : Variation (A.product B).M (s+r) := V.productSum W hw
  let Z := U.pullback S.regular
  let G := lieSpace (Z.rational_genericGroup S.B.smooth t)
  let T := (part F P.val).map (leftBlock s r)
  let H := parabolicSpace U.label (U.H (S.val t) (S.val t))
  have hmon : lieSpace (U.rational_algebraicMonodromy (S.val t)) ≤ G ⊔ T := by
    intro X hX
    obtain ⟨ha,hb,hc⟩ := V.productSum_lie W hw _ hX
    rw [hc]
    exact (sup_le_sup_right (Z.lie_algebraicMonodromy_le S.B.smooth t) T)
      (span_blocks h he hf P _ hb _ ha)
  have hpt : U.pointLieSpace (S.val t) ≤ G :=
    lieSpace_mono (Z.markedGroup_rational (Z.covers t)) (Z.rational_genericGroup S.B.smooth t)
      (pointGroup_le _ _ _ (Z.rational_genericGroup S.B.smooth t) (Z.torus_subset_genericGroup t))
  have hle : U.data.a (whole (A.product B).X) ≤ Filtered.rank H G + Filtered.rank H T :=
    (U.domain_le_monodromy_sup_point (S.val t)).trans
      ((Filtered.rank_mono H (sup_le hmon (hpt.trans le_sup_left))).trans (Filtered.rank_sup_le H G T))
  have hz : Filtered.rank H G = U.data.a Y :=
    (Z.domain_eq_generic_rank t).symm.trans
      ((U.pullback_ranks S.regular (A.product B).smooth _).2.trans (congrArg U.data.a S.image_of_whole))
  have heq : Filtered.rank H T = Filtered.rank
      (parabolicSpace W.label (W.H (S.val t).snd (S.val t).snd)) (part F P.val) := by
    apply Filtered.rank_map_of_iff
    intro X _
    exact (block_mem_parabolic _ _ _ _ _ _).trans ⟨And.left,fun hX => ⟨hX,(parabolicSpace _ _).zero_mem⟩⟩
  rw [hz,heq] at hle
  exact sub_le_iff_le_add'.mpr hle

end
end ZilberPink.Coordinates.Variation
