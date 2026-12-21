import ZilberPink.BKUDualGraph
import ZilberPink.BKUDualAction
import ZilberPink.TRGenericGroup

/-!
# Filtered adjoint comparisons over dominant correspondences

The graph of the monodromy Lie algebra of a smooth piece
is invariant under the local Hodge tori. It gives one
constant linear isomorphism in the two local markings.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function HodgeSum
noncomputable section

variable {A B : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s)
    (hw : W.weight = V.weight) {x : A.X} {y : B.X}
    (D : V.MonodromySplit A.smooth x) (E : W.MonodromySplit B.smooth y)
    (hv : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy x)))
    (hw' : NoProperRationalIdeal (lieSpace (W.rational_algebraicMonodromy y)))
    {Y : Subvariety (A.product B).X}
    (h₁ : (A.M.regular_fst B.M).imageClosure Y = whole A.X)
    (h₂ : (A.M.regular_snd B.M).imageClosure Y = whole B.X)
    (hr : (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole (A.product B).X))
    (P : SmoothPiece (A.product B) Y) (t : P.B.X)

include hv hw' h₁ h₂ hr in
theorem dual_tori :
    ∃ T : Vec D.s ≃ₗ[ℂ] Vec E.s, P.B.M.Near t fun u =>
      (P.val u).fst ∈ D.moving.variation.patch (P.val t).fst ∧
      (P.val u).snd ∈ E.moving.variation.patch (P.val t).snd ∧
      ∀ z : ℂ, z ≠ 0 → ∀ v,
        T ((torusOperator 0 D.moving.label (D.moving.H (P.val t).fst (P.val u).fst) z).mulVec v) =
          (torusOperator 0 E.moving.label (E.moving.H (P.val t).snd (P.val u).snd) z).mulVec (T v) := by
  let U : Variation (A.product B).M (s+r) := V.productSum W hw
  let J := U.pullback P.regular
  let a := (P.val t).fst
  let b := (P.val t).snd
  obtain ⟨F,hF,hC,_⟩ := D.exists_original_monodromy
  obtain ⟨K,hK,hL,_⟩ := E.exists_original_monodromy
  obtain ⟨T,hT⟩ := (V.dual_properGraph W hw h₁ h₂ hr P t).exists_intertwiner
    (V.noProperRationalIdeal_at hv a) (W.noProperRationalIdeal_at hw' b) (hF a) (hK b)
  have hJ := (J.exists_genericGroup_near P.B.smooth (J.openPatch t t (J.covers t))).1
  have hf := ((A.M.regular_fst B.M).comp P.regular).preimage_near (y:=t)
    (D.moving.variation.openPatch a a (D.moving.variation.covers a))
  have hg := ((A.M.regular_snd B.M).comp P.regular).preimage_near (y:=t)
    (E.moving.variation.openPatch b b (E.moving.variation.covers b))
  unfold GroupGerm at hJ
  refine ⟨T,((hf.and hg).and hJ).mono ?_⟩
  rintro u ⟨⟨hu,hu'⟩,hm⟩
  obtain ⟨hi,hG⟩ := hm (mem_univ u)
  refine ⟨hu,hu',fun z hz => ?_⟩
  let c := (P.val u).fst
  let d := (P.val u).snd
  have hc := (V.polarized a c hi.2).basis
  have hd := (W.polarized b d hi.1).basis
  let X := torusOperator V.weight V.label (V.H a c) z
  let Z := torusOperator W.weight W.label (W.H b d) z
  have hX : X.det ≠ 0 := torus_invertible _ _ _ hc (torusOperator_mem _ _ _ hc hz)
  have hZ : Z.det ≠ 0 := torus_invertible _ _ _ hd (torusOperator_mem _ _ _ hd hz)
  have hh := hG (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ (J.polarized _ _ hi).basis hz))
  change torusOperator W.weight (Fin.append W.label V.label) (block (W.H b d) (V.H a c)) z ∈ J.genericGroup t at hh
  rw [torus_block _ _ _ hd hc,show torusOperator W.weight V.label (V.H a c) z = X by rw [hw]] at hh
  have hn := (J.rational_algebraicMonodromy t).groupNormalizer_le (J.normalMonodromy_smooth P.B.smooth t hh)
  apply hT X Z _ _ hX hZ hn
  · unfold X
    rw [EndHodge.action_torusOperator _ _ hc hz]
    exact hC a c hu z hz
  unfold Z
  rw [EndHodge.action_torusOperator _ _ hd hz]
  exact hL b d hu' z hz

include hv hw' h₁ h₂ hr in
theorem dual_comparison :
    ∃ T : Vec D.s ≃ₗ[ℂ] Vec E.s, P.B.M.Near t fun u => ∀ p : ℤ,
      T '' step D.moving.variation.label (D.moving.variation.H (P.val t).fst (P.val u).fst) p =
        step E.moving.variation.label (E.moving.variation.H (P.val t).snd (P.val u).snd) p := by
  obtain ⟨T,hT⟩ := V.dual_tori W hw D E hv hw' h₁ h₂ hr P t
  exact ⟨T,hT.mono fun _ h p => DualLie.image_step (D.moving.basis _ _ h.1)
    (E.moving.basis _ _ h.2.1) h.2.2 p⟩

end
end ZilberPink.Coordinates.Variation
