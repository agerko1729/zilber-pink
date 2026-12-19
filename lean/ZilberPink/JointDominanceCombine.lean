import ZilberPink.JointDominanceCover

/-!
# Combining linear comparisons of loop matrices

Pullback and direct sum preserve a comparison. The linear
map on a direct sum uses only the diagonal blocks.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function HodgeSum
noncomputable section

variable {A B : ModelObj} {r s t u : ℕ} {z : A.X} {x : B.X} {f : B.X → A.X}
    {V : Variation A.M r} {W : Variation A.M s} {D : Variation A.M t} {E : Variation A.M u}
    {F : Mat r →ₗ[ℂ] Mat s}

theorem LoopInclusion.pullback (h : V.LoopInclusion W z) (hf : B.M.RegularInCharts A.M f) (y : B.X) :
    (V.pullback hf).LoopInclusion (W.pullback hf) y := by
  obtain ⟨X,hi,he⟩ := h.change_point (f y)
  refine ⟨X,hi,fun g => ?_⟩
  rw [V.piMatrices_pullback,W.piMatrices_pullback]
  exact he (hf.loops y g)

theorem LoopMap.trans {G : Mat s →ₗ[ℂ] Mat t} (h : V.LoopMap W z F) (h' : W.LoopMap D z G) :
    V.LoopMap D z (G.comp F) :=
  fun γ => (congrArg G (h γ)).trans (h' γ)

private def blockLinear (P : Mat r →ₗ[ℂ] Mat s) (Q : Mat t →ₗ[ℂ] Mat u) : Mat (r+t) →ₗ[ℂ] Mat (s+u) where
  toFun T := block (P (firstMat T)) (Q (secondMat T))
  map_add' X Y := by
    rw [show firstMat (X+Y) = firstMat X + firstMat Y from rfl,
      show secondMat (X+Y) = secondMat X + secondMat Y from rfl,map_add,map_add]
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  map_smul' c X := by
    rw [show firstMat (c • X) = c • firstMat X from rfl,
      show secondMat (c • X) = c • secondMat X from rfl,map_smul,map_smul,RingHom.id_apply]
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem LoopMap.directSum {G : Mat t →ₗ[ℂ] Mat u} (h : V.LoopMap W z F) (h' : D.LoopMap E z G)
    (hw : V.weight = D.weight) (hw' : W.weight = E.weight) :
    ∃ J, (V.directSum D hw).LoopMap (W.directSum E hw') z J := by
  refine ⟨blockLinear F G,fun γ => ?_⟩
  rw [directSum_transport,directSum_transport]
  change block (F (firstMat (block _ _))) (G (secondMat (block _ _))) = _
  rw [firstMat_block,secondMat_block,h γ,h' γ]

variable {T : IntegralEmbedding (r*r) s} {U : IntegralEmbedding (r*r) t}
    (P : (V.based A.smooth z).endomorphisms.Subsystem T) (Q : (V.based A.smooth z).endomorphisms.Subsystem U)
    (h : T.space ⊔ U.space = V.monodromySpace z) (hd : Disjoint T.space U.space)

include P Q h hd in
theorem Subsystem.realization_of_split (R : P.variation.MovingLoopRealization A.smooth)
    {g : A.X → B.X} (hg : A.M.RegularInCharts B.M g) (hb : B.M.StableOverAlgebraics)
    (S : WeightedVariation B.M 0) (hq : (S.V.pullback hg).LoopInclusion Q.variation z) :
    Nonempty (V.MovingLoopRealization A.smooth) := by
  let x := R.f R.z
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨N⟩ := V.exists_monodromySplit_smooth A.smooth x
  obtain ⟨L⟩ := P.variation.exists_monodromySplit_smooth A.smooth z
  have ht := (L.loopInclusion_change R.D).trans (P.loopInclusion_of_split Q h hd L)
  have hu := ((M.loopInclusion_sum P Q h).change_point x).trans (N.loopInclusion_change M)
  obtain ⟨_,hT⟩ := (ht.pullback R.map R.z).loopMap
  obtain ⟨_,hU⟩ := (hu.pullback R.map R.z).loopMap
  obtain ⟨_,hQ⟩ := (hq.pullback R.map R.z).loopMap
  obtain ⟨_,hF⟩ := (R.loops.trans hT).directSum hQ (R.W.weight.trans S.weight.symm) rfl
  let J := R.B.product B
  let H : WeightedVariation J.M 0 := (WeightedVariation.pullback (R.B.M.regular_fst B.M) R.W).plus
    (WeightedVariation.pullback (R.B.M.regular_snd B.M) S)
  let j : R.C.X → J.X := fun y => ProjectiveModel.Product.mk (R.j y) (g (R.f y))
  have hj : R.C.M.RegularInCharts J.M j := R.regular.segreMk (hg.comp R.map)
  have hJ : J.M.StableOverAlgebraics := R.B.M.stableOverAlgebraics_segre B.M R.stable hb
  have hx : ∃ X, (H.V.pullback hj).LoopMap (N.moving.variation.pullback R.map) R.z X := ⟨_,hF.trans hU⟩
  obtain ⟨X,hX⟩ := hx
  exact ⟨⟨R.C,R.f,R.map,R.covering,R.onto,R.fibers,R.z,N,J,hJ,H,j,hj,X,hX⟩⟩

end
end ZilberPink.Coordinates.Variation
