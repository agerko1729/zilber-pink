import ZilberPink.BKUAnchorIncrementRank
import ZilberPink.GradingLieNormalizer
import ZilberPink.MTDirectQuotient

/-!
# A normalizing kernel and growth of the two orbit dimensions

Both projected spaces are measured at the flag of the center.
The left projection of the right kernel need only normalize the
left point Lie algebra. Its off-diagonal part then already belongs
to that Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}

theorem ChartQuotient.filtered_strict_of_le {U : Variation M r} {V : Variation M s}
    {z q : X} {P : MTQuotient r s}
    (hz : U.ChartQuotient V z z P z) (hq : U.ChartQuotient V z z P q)
    (hsub : U.markedGroup z z ⊆ U.markedGroup z q) :
    Filtered.Strict P.l (parabolicSpace U.label (U.H z z))
      (parabolicSpace V.label (V.H z z)) (U.chartLieSpace hq.1) :=
  hz.2.2.filtered_strict (U.polarized _ _ hz.1).basis (V.polarized _ _ hz.2.1).basis
    (U.markedGroup_rational hq.1) ((torus_le_pointGroup _ _ _).trans hsub)
    (fun _ hT => hq.2.2.respects_lie (U.polarized _ _ hq.1).basis hT)

variable [IrreducibleSpace X] (U : Variation M r) (V : Variation M s)
  (hw : U.weight = V.weight) {E : Subvariety X} {z q : X}

theorem increment_le_of_kernel (hq : q ∈ (U.directSum V hw).patch z)
    (hsub : (U.directSum V hw).markedGroup z z ⊆ (U.directSum V hw).markedGroup z q)
    (hl : U.data.a E ≤ Filtered.rank (parabolicSpace U.label (U.H z z))
      (((U.directSum V hw).chartLieSpace hq).map (projLeft r s).l))
    (hr : Filtered.rank (parabolicSpace V.label (V.H z z))
      (((U.directSum V hw).chartLieSpace hq).map (projRight r s).l) ≤ V.data.a E)
    (hn : ∀ T ∈ (U.directSum V hw).chartLieSpace hq, (projRight r s).l T = 0 →
      (projLeft r s).l T ∈ lieSpace (rational_normalizer
        (GradingLie.rational_lie (U.markedGroup_rational (U.covers z))))) :
    U.data.a E - U.pointOrbitRank z ≤ V.data.a E - V.pointOrbitRank z := by
  let W := U.directSum V hw
  let G := W.chartLieSpace hq
  let L := W.pointLieSpace z
  let P := projLeft r s
  let Q := projRight r s
  let F := parabolicSpace W.label (W.H z z)
  let C := parabolicSpace U.label (U.H z z)
  let D := parabolicSpace V.label (V.H z z)
  have hP (t : X) (ht : t ∈ W.patch z) : W.ChartQuotient U z z P t :=
    ⟨ht, ht.1, U.directSum_compatible_left V hw ht⟩
  have hQ (t : X) (ht : t ∈ W.patch z) : W.ChartQuotient V z z Q t :=
    ⟨ht, ht.2, U.directSum_compatible_right V hw ht⟩
  have hp := hP z (W.covers z)
  have hq' := hQ z (W.covers z)
  have he : L.map P.l = U.pointLieSpace z := by
    obtain ⟨_, _, h, _⟩ := hp.projection rfl
    exact h
  have he' : L.map Q.l = V.pointLieSpace z := by
    obtain ⟨_, _, h, _⟩ := hq'.projection hw
    exact h
  have hle : L ≤ G :=
    lieSpace_mono (W.markedGroup_rational (W.covers z)) (W.markedGroup_rational hq) hsub
  have hf : G ⊓ F ≤ C.comap P.l := by
    have h := hp.filtered_strict_of_le (hP q hq) hsub
    exact Submodule.map_le_iff_le_comap.mp (h.le.trans inf_le_right)
  have hg : Filtered.Strict Q.l F D G := hq'.filtered_strict_of_le (hQ q hq) hsub
  let N := rational_normalizer (GradingLie.rational_lie (U.markedGroup_rational (U.covers z)))
  have hc : GradingLie.Closed (U.pointLieSpace z) :=
    GradingLie.closed_lie (U.markedGroup_rational (U.covers z))
  have hN : (L ⊔ (G ⊓ Q.l.ker)).map P.l ≤ lieSpace N := by
    rw [Submodule.map_sup, he]
    refine sup_le (fun T hT => lie_normalizer_iff.mpr (hc T hT)) ?_
    rintro _ ⟨T, ⟨hT, h₀⟩, rfl⟩
    exact hn T hT h₀
  have hb := (U.polarized z z (U.covers z)).basis
  have hk : Filtered.rank C ((L ⊔ (G ⊓ Q.l.ker)).map P.l) ≤ Filtered.rank C (L.map P.l) := by
    rw [he]
    exact GradeProjection.rank_le_of_normalizes hb (grade_mem_lie U.weight U.label _ hb) hc
      (fun _ hT => lie_normalizer_iff.mp (hN hT))
  have h := Filtered.increment_le_of_kernel hle hf hg hk
  rw [he, he'] at h
  exact (sub_le_sub_right hl _).trans (h.trans (sub_le_sub_right hr _))

end ZilberPink.Coordinates.Variation
