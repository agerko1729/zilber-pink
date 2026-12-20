import ZilberPink.BKUAnchorIncrementKernel

/-!
# Measuring two generic groups at one center

The generic joint Lie space on a sheet can be realized arbitrarily
close to the center. The filtered ranks of a projected space and
of the corresponding kernel can only fall under specialization.
Strictness and constancy of the joint rank force equality for both.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r s : ℕ} {M : ProjectiveModel X n} {E : Subvariety X} {z : X}

theorem rank_projection_at_center {U : Variation M r} {V : Variation M s}
    {P : MTQuotient r s} (hs : M.Smooth) (h : U.LocalHodgeQuotient V)
    (hp : M.Near z (U.ChartQuotient V z z P))
    {q : X} (hq : q ∈ U.patch z) (hle : U.markedGroup z z ⊆ U.markedGroup z q)
    (hr : Filtered.rank (parabolicSpace U.label (U.H z z)) (U.chartLieSpace hq) = U.data.a E)
    (hg : ∀ T : X → Prop, M.Near z T → ∃ t ∈ (E : Set X), ∃ ht : t ∈ U.patch z,
      T t ∧ U.chartLieSpace ht = U.chartLieSpace hq ∧ U.pointOrbitRank t = U.data.a E) :
    Filtered.rank (parabolicSpace V.label (V.H z z)) ((U.chartLieSpace hq).map P.l) =
      V.data.a E := by
  let F := parabolicSpace U.label (U.H z z)
  let D := parabolicSpace V.label (V.H z z)
  let G := U.chartLieSpace hq
  let K := G ⊓ P.l.ker
  let L := G.map P.l
  obtain ⟨t, htE, ht, ⟨hc, hk, hl⟩, he, ha⟩ := hg _
    (hp.and ((U.near_filtered_rank_ge hs (U.covers z) K).and
      (V.near_filtered_rank_ge hs (V.covers z) L)))
  have hb := h.max_of_max hs htE ha
  have hu : Filtered.Strict P.l F D G := by
    apply hp.self.2.2.filtered_strict (U.polarized _ _ (U.covers z)).basis
      (V.polarized _ _ (V.covers z)).basis (U.markedGroup_rational hq)
      ((torus_le_pointGroup _ _ _).trans hle)
    intro A hA
    have hAt : A ∈ U.chartLieSpace ht := he.symm ▸ (show A ∈ U.chartLieSpace hq from hA)
    exact hc.2.2.respects_lie (U.polarized _ _ ht).basis hAt
  have hd := hc.projection h.1
  have hk' : Filtered.rank F K ≤ U.data.a E - V.data.a E := by
    rw [← ha, ← hb, hd.increment ht, he]
    exact hk
  have hl' : Filtered.rank D L ≤ V.data.a E := by
    obtain ⟨_, ht', hm, _⟩ := hd
    rw [← hb, V.chart_orbitRank ht', ← hm, he]
    exact hl
  have he' : Filtered.rank F G - Filtered.rank D L = Filtered.rank F K := hu.rank_sub_image
  change Filtered.rank F G = _ at hr
  change Filtered.rank D L = _
  omega

/-- Both summands attain their generic filtered ranks in the
marking and at the flags of the prescribed center. -/
theorem exists_generic_kernel_mark (U : Variation M r) (V : Variation M s)
    (hw : U.weight = V.weight) (hs : M.Smooth) (hz : z ∈ (E : Set X))
    {T : X → Prop} (ht : M.Near z T) :
    ∃ q ∈ (E : Set X), ∃ hq : q ∈ (U.directSum V hw).patch z, T q ∧
      (U.directSum V hw).pointOrbitRank q = (U.directSum V hw).data.a E ∧
      (U.directSum V hw).markedGroup z z ⊆ (U.directSum V hw).markedGroup z q ∧
      Filtered.rank (parabolicSpace (U.directSum V hw).label ((U.directSum V hw).H z z))
        ((U.directSum V hw).chartLieSpace hq) = (U.directSum V hw).data.a E ∧
      Filtered.rank (parabolicSpace U.label (U.H z z))
        (((U.directSum V hw).chartLieSpace hq).map (projLeft r s).l) = U.data.a E ∧
      Filtered.rank (parabolicSpace V.label (V.H z z))
        (((U.directSum V hw).chartLieSpace hq).map (projRight r s).l) = V.data.a E := by
  let W := U.directSum V hw
  have hl : M.Near z (W.ChartQuotient U z z (projLeft r s)) :=
    (W.openPatch z z (W.covers z)).mono fun t h =>
      ⟨h, h.1, U.directSum_compatible_left V hw h⟩
  have hr : M.Near z (W.ChartQuotient V z z (projRight r s)) :=
    (W.openPatch z z (W.covers z)).mono fun t h =>
      ⟨h, h.2, U.directSum_compatible_right V hw h⟩
  obtain ⟨y, hy, hle, ha, hgen⟩ :=
    exists_generic_projection hs hz (hl.mono fun _ h => h.projection rfl)
  have hg (S : X → Prop) (hS : M.Near z S) :
      ∃ t ∈ (E : Set X), ∃ h : t ∈ W.patch z,
        S t ∧ W.chartLieSpace h = W.chartLieSpace hy ∧ W.pointOrbitRank t = W.data.a E := by
    obtain ⟨t, htE, h, _, hS', he, hb, _⟩ := hgen S hS
    exact ⟨t, htE, h, hS', he, hb⟩
  obtain ⟨q, hqE, hq, hT, he, hb⟩ := hg T ht
  have hyq : W.markedGroup z y ⊆ W.markedGroup z q :=
    (W.markedGroup_rational hq).pointGroup_subset_of_lie (W.polarized _ _ hy).basis he.ge
  refine ⟨q, hqE, hq, hT, hb, hle.trans hyq, ?_, ?_, ?_⟩
  · exact he.symm ▸ ha
  · exact he.symm ▸ rank_projection_at_center hs (U.directSum_quotient_left V hw) hl hy hle ha hg
  · exact he.symm ▸ rank_projection_at_center hs (U.directSum_quotient_right V hw) hr hy hle ha hg

end ZilberPink.Coordinates.Variation
