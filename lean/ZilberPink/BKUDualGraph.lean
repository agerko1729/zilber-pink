import ZilberPink.BKUDualKernel
import ZilberPink.BKUAnchorSimplePullback
import ZilberPink.AffinePowerMonodromy
import ZilberPink.ComparisonTraceAction
import ZilberPink.MatchingLieDominant
import ZilberPink.PeriodSlicePieces

/-!
# A dominant correspondence with smaller orbit dimension

The image on either factor has finite index on loops. The drop
forces the joint monodromy Lie algebra to be strictly smaller
than the full external sum, in every marking.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function HodgeSum
noncomputable section

variable {A B : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s)
    (hw : W.weight = V.weight) {Y : Subvariety (A.product B).X}
    (h₁ : (A.M.regular_fst B.M).imageClosure Y = whole A.X)
    (h₂ : (A.M.regular_snd B.M).imageClosure Y = whole B.X)
    (hr : (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole (A.product B).X))
    (P : SmoothPiece (A.product B) Y) (t : P.B.X)

include h₁ h₂ hr in
theorem dual_properGraph :
    DualLie.ProperGraph (lieSpace (V.rational_algebraicMonodromy (P.val t).fst))
      (lieSpace (W.rational_algebraicMonodromy (P.val t).snd))
      (lieSpace (((V.productSum W hw).pullback P.regular).rational_algebraicMonodromy t)) := by
  let U : Variation (A.product B).M (s+r) := V.productSum W hw
  let J := U.pullback P.regular
  let hf := (A.M.regular_fst B.M).comp P.regular
  let hg := (A.M.regular_snd B.M).comp P.regular
  have hdf : DenseRange (fun u => (P.val u).fst) := by
    intro x
    have he := P.closure_projection (A.M.regular_fst B.M)
    exact he.ge ((congrArg (fun u : Subvariety A.X => (u : Set A.X)) h₁).ge (mem_univ x))
  have hdg : DenseRange (fun u => (P.val u).snd) := by
    intro x
    have he := P.closure_projection (A.M.regular_snd B.M)
    exact he.ge ((congrArg (fun u : Subvariety B.X => (u : Set B.X)) h₂).ge (mem_univ x))
  have htr (γ : Path (P.B.M.point t) (P.B.M.point t)) :
      (J.transportChange γ).l =
        block ((W.pullback hg).transportChange γ).l ((V.pullback hf).transportChange γ).l := by
    rw [show J.transportChange γ = U.transportChange (P.regular.onPath γ) from
      U.pullback_transportChange P.regular γ,V.pullback_transportChange,W.pullback_transportChange]
    exact V.productSum_transport W hw (P.regular.onPath γ)
  have hR : J.LoopMap (V.pullback hf) t (projRight s r).l := by
    intro γ
    rw [htr]
    exact (projRight s r).l_eq (project_right _ _)
  have hL : J.LoopMap (W.pullback hg) t (projLeft s r).l := by
    intro γ
    rw [htr]
    exact (projLeft s r).l_eq (project_left _ _)
  have hlt : J.data.a (whole P.B.X) < U.data.a (whole (A.product B).X) := by
    rw [show J.data.a (whole P.B.X) = _ from
      (U.pullback_ranks P.regular (A.product B).smooth _).2,P.image_of_whole]
    exact hr
  have hh := U.lie_monodromy_pullback_lt_of_domain_lt P.regular t hlt
  let K := J.rational_algebraicMonodromy t
  refine ⟨fun σ _ h => K.map_mem_lie σ h,fun _ ha _ hb => K.commutator_mem_lie ha hb,?_,?_,?_,?_⟩
  · intro T hT
    obtain ⟨ha,hb,he⟩ := V.productSum_lie W hw _ (hh.le hT)
    exact ⟨_,hb,_,ha,he⟩
  · intro X hX
    obtain ⟨T,hT,rfl⟩ := (hR.map_lie.trans (V.pullback_monodromy_lie_of_dense hf hdf t)).ge hX
    obtain ⟨ha,_,he⟩ := V.productSum_lie W hw _ (hh.le hT)
    exact ⟨_,ha,he ▸ hT⟩
  · intro X hX
    obtain ⟨T,hT,rfl⟩ := (hL.map_lie.trans (W.pullback_monodromy_lie_of_dense hg hdg t)).ge hX
    obtain ⟨_,hb,he⟩ := V.productSum_lie W hw _ (hh.le hT)
    exact ⟨_,hb,he ▸ hT⟩
  intro hs
  apply hh.not_ge
  intro T hT
  obtain ⟨ha,hb,he⟩ := V.productSum_lie W hw _ hT
  rw [he]
  exact hs _ hb _ ha

end
end ZilberPink.Coordinates.Variation
