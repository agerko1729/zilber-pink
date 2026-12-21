import ZilberPink.BKUCoupledProjected
import ZilberPink.BKUCoupledMatch
import ZilberPink.BKUCoupledLoss

/-!
# The part of a dominant correspondence responsible for its dimension loss

Orthogonal complements of the kernels of the subdirect sum
yield rectangular maps in both directions. The filtration
on the second projected Lie algebra detects the loss.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function HodgeSum CoupledLie
noncomputable section

variable {A B : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s)
    (hw : W.weight = V.weight) {x : A.X} {y : B.X}
    (D : V.MonodromySplit A.smooth x) (E : W.MonodromySplit B.smooth y)
    {Y : Subvariety (A.product B).X}
    (h₁ : (A.M.regular_fst B.M).imageClosure Y = whole A.X)
    (h₂ : (A.M.regular_snd B.M).imageClosure Y = whole B.X)
    (hr : (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole (A.product B).X))
    (P : SmoothPiece (A.product B) Y) (t : P.B.X)

private theorem coupled_invariant
    {F : IntegralEmbedding (r*r) D.s} {K : IntegralEmbedding (s*s) E.s}
    (hF : Adjoint V D.moving.variation (P.val t).fst F)
    (hK : Adjoint W E.moving.variation (P.val t).snd K) :
    let J := lieSpace (((V.productSum W hw).pullback P.regular).rational_algebraicMonodromy t)
    P.B.M.Near t fun u => ∀ z ≠ 0, ∀ m n, (m,n) ∈ relate F K J →
      ((torusOperator 0 D.moving.label (D.moving.H (P.val t).fst (P.val u).fst) z).mulVec m,
       (torusOperator 0 E.moving.label (E.moving.H (P.val t).snd (P.val u).snd) z).mulVec n) ∈ relate F K J := by
  let U : Variation (A.product B).M (s+r) := V.productSum W hw
  let J := U.pullback P.regular
  let a := (P.val t).fst
  let b := (P.val t).snd
  have hJ := (J.exists_genericGroup_near P.B.smooth (J.openPatch t t (J.covers t))).1
  have hf := ((A.M.regular_fst B.M).comp P.regular).preimage_near (y:=t)
    (D.moving.variation.openPatch a a (D.moving.variation.covers a))
  have hg := ((A.M.regular_snd B.M).comp P.regular).preimage_near (y:=t)
    (E.moving.variation.openPatch b b (E.moving.variation.covers b))
  unfold GroupGerm at hJ
  refine ((hf.and hg).and hJ).mono ?_
  rintro u ⟨⟨hu,hu'⟩,hm⟩
  obtain ⟨hi,hG⟩ := hm (mem_univ u)
  intro z hz m n hmn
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
  exact invariant hX hZ hn (hF.torus hi.2 hu hz) (hK.torus hi.1 hu' hz) hmn

include h₁ h₂ hr in
theorem coupled_comparison :
    ∃ (L : Matrix (Fin E.s) (Fin D.s) ℂ) (R : Matrix (Fin D.s) (Fin E.s) ℂ),
      (L*R)*(L*R) = L*R ∧ (∀ σ : ℂ ≃+* ℂ, (L*R).map σ = L*R) ∧
      (∀ T ∈ E.moving.variation.genericGroup (P.val t).snd, Commute (L*R) T) ∧
      (V.productSum W hw).data.a (whole (A.product B).X) - (V.productSum W hw).data.a Y ≤
        Filtered.rank (parabolicSpace E.moving.label (E.moving.H (P.val t).snd (P.val t).snd))
          ((lieSpace (E.moving.variation.rational_genericGroup B.smooth (P.val t).snd)).map (sandwich (L*R) (L*R))) ∧
      P.B.M.Near t fun u => CoupledLie.Comparison D.moving.variation E.moving.variation (P.val t).fst (P.val t).snd
        L R (P.val u).fst (P.val u).snd := by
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
  obtain ⟨F,hF⟩ := exists_adjoint V (P.val t).fst D
  obtain ⟨K,hK⟩ := exists_adjoint W (P.val t).snd E
  have h := V.dual_properGraph W hw h₁ h₂ hr P t
  let J := lieSpace (((V.productSum W hw).pullback P.regular).rational_algebraicMonodromy t)
  obtain ⟨L,R,G,he,hG,hc⟩ := exists_comparison D.moving.variation E.moving.variation hF.weight hK.weight
    hf hg hdf hdg t (relate F K J) (onto_first h hF.space hK.space) (onto_second h hF.space hK.space)
    (fun σ _ _ hk => rational_relate h σ hk) (coupled_invariant V W hw D E P t hF hK)
  refine ⟨L,R,?_⟩
  rw [he]
  exact ⟨G.idempotent,G.rational,hG,(V.coupled_loss W hw P t h hF.space hK.space G).trans
    (hK.rank_le_projected G.idempotent hG),hc⟩

end
end ZilberPink.Coordinates.Variation
