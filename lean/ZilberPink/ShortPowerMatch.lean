import ZilberPink.ShortPowerInput
import ZilberPink.MatchingLieNonmeagre
import ZilberPink.SurjectiveLift
import ZilberPink.MultisectionDominant
import ZilberPink.PeriodSliceInduction

/-!
# Comparing to low-dimensional inputs by a multisection

A dominant correspondence for orbit-rank matching admits
a multisection of the source dimension. This keeps the
target inputs within the given dimension bound. The
correspondence only needs to exist on each smooth slice.
-/

namespace ZilberPink.Coordinates.ShortPower

open Set Function WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ} {d : ℕ} (V : WeightedVariation A.M w) (W : WeightedVariation B.M w)

theorem open_of_matches (hd : sdim (whole A.X) ≤ d) (hh : Inputs d W.V)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W)) : V.V.OpenOrbitBound := by
  obtain ⟨C,f,g,hf,hg,hf',hm⟩ := (V.nonmeagre_matches_iff_correspondence W).mp hn
  obtain ⟨S⟩ := hf.exists_multisection hf'
  have hp : DenseRange S.piece.val := dense_iff_closure_eq.mpr S.piece.closure_range
  have hs : DenseRange (f ∘ S.g) := hp.comp S.onto_finite.1.denseRange S.piece.regular.continuous
  have he : sdim (whole S.C.X) = sdim (whole S.piece.B.X) := by
    rw [← S.map.sdim_imageClosure_of_finite_fibers S.onto_finite.2,
      S.map.imageClosure_whole S.onto_finite.1.denseRange]
    rfl
  have hc : sdim (whole S.C.X) ≤ d := (he.trans S.piece.dimension_of_whole).trans_le hd
  let h₁ := hf.comp S.regular
  let h₂ := hg.comp S.regular
  let U := pullback h₁ V
  let T := pullback h₂ W
  have ha (x : S.C.X) : (U.plus T).V.pointOrbitRank x = T.V.pointOrbitRank x := hm (S.g x)
  have hq := MovingField.right U T
  have hr : (U.plus T).V.data.a (whole S.C.X) = T.V.data.a (whole S.C.X) := by
    obtain ⟨x,hx,hmax⟩ := ((U.plus T).V.domain_isGreatest (whole S.C.X)).1
    exact hmax.symm.trans ((ha x).trans (hq.max_of_max S.C.smooth hx hmax))
  exact Variation.openOrbitBound_of_correspondence (B:=S.C) h₁ (hh.pullback h₂ hc)
    (MovingField.left U T) hq hr (h₁.imageClosure_whole hs)

theorem finite_of_matches {I : Type*} [Countable I] (C : I → ModelObj) (U : ∀ i, WeightedVariation (C i).M w)
    (hp : V.V.data.p (whole A.X) ≤ d) (hu : ∀ i, Inputs d (U i).V)
    (hm : ∀ x, ∃ i y, V.OrbitMatch (U i) x y) : V.V.FiniteOptima := by
  apply V.V.finiteOptima_iff_nondense_slices.mpr
  intro D f hf _ _ he
  have hd : sdim (whole D.X) ≤ d := by
    rw [← he,V.V.pullback_period hf A.smooth]
    exact (V.V.period_mono (le_whole _)).trans hp
  let R := pullback hf V
  have ht : (⋃ i, R.matchedPoints (U i)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,y,hy⟩ := hm (f x)
    exact mem_iUnion.mpr ⟨i,y,hy⟩
  have hh : R.V.OpenOrbitBound := by
    letI := D.M.locallyCompactSpace_points
    letI : Nonempty D.M.Points := Nonempty.map D.M.point inferInstance
    by_contra hn
    have h₀ : IsMeagre (D.M.value ⁻¹' ⋃ i, R.matchedPoints (U i)) := by
      rw [preimage_iUnion]
      exact isMeagre_iUnion fun i => by_contra fun h => hn (open_of_matches R (U i) hd (hu i) h)
    rw [ht,preimage_univ] at h₀
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty h₀
  exact hh.nondense he

end
end ZilberPink.Coordinates.ShortPower
