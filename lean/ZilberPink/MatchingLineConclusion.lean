import ZilberPink.MatchingLineTest
import ZilberPink.MatchingLineSlice
import ZilberPink.MatchingLineLoops
import ZilberPink.MatchingLineRestrict
import ZilberPink.MatchingLineGeneric

/-!
# Reduction of the realization problem to punctured lines

A failure of matching survives restriction to a suitable
affine line. The line is surjective on fundamental groups
and contains a point of maximal orbit dimension outside
the countably many exceptional subvarieties.
-/

namespace ZilberPink.Coordinates

open Function Set AffinePrincipal
noncomputable section

theorem ComplexLineMatches.varying (h : ComplexLineMatches) : VaryingArithmeticMatches := by
  intro d
  cases d with
  | zero => intro _ _ _ _ _ _ _ _ _ hn; exact (Nat.lt_irrefl 0 hn).elim
  | succ d =>
    intro p hp _ A V z hF hr hm _ hi ha hn
    obtain ⟨U,hu,hne,hU⟩ := PathCover.exists_open_affineSlices hp
    let E := points p
    obtain ⟨x,hx,hmax,hbad⟩ := V.exists_bad_mark hn (E.isOpenMap U hu) (hne.image E)
    obtain ⟨y,hy,hy'⟩ := hx
    obtain ⟨L,hL⟩ := hU y hy
    let B := obj L.equation L.equation_ne
    let f : B.X → A.X := L.parametrization
    have hf : B.M.RegularInCharts A.M f := L.regular_parametrization
    have ht : x ∈ range f := by
      rw [← show into p y = x from congrArg A.M.value hy']
      exact L.full_range y hL
    obtain ⟨u,he⟩ := ht
    have hxm : V.V.pointOrbitRank (f u) = V.V.data.a (whole A.X) := he ▸ hmax
    have hl (b : B.X) : Surjective (FundamentalGroup.map hf.onPoints (B.M.point b)) :=
      L.loops_parametrization hp _
    let W := WeightedVariation.pullback hf V
    have hW : W.V.FullMonodromyLie B.smooth u :=
      V.V.full_pullback_of_loops_max hf hxm hl (hF.at_point _)
    have hm' (b : B.X) : W.V.monodromyDimension b = W.r := by
      change (V.V.pullback hf).monodromyDimension b = V.r
      rw [Variation.monodromyDimension,V.V.monodromy_lie_pullback_of_loops hf hl]
      exact hm (f b)
    have hp' : W.V.data.p (whole B.X) = 1 :=
      V.V.period_one_of_surjective_loops hf hl (dimension L.equation L.equation_ne) (by omega)
    have ha' : 1 < W.V.data.a (whole B.X) :=
      (show 1 < V.V.data.a (whole A.X) by omega).trans_eq (V.V.domain_pullback_of_max hf hxm).symm
    exact h.full L.equation L.equation_ne W u hW hr hm' hp' ha' (hbad B f hf ⟨u,he⟩)

theorem ComplexLineMatches.affine (h : ComplexLineMatches) : ComplexAffineMatches :=
  h.varying.fixed

theorem complexAffineMatches_iff_line : ComplexAffineMatches ↔ ComplexLineMatches :=
  ⟨ComplexAffineMatches.line,ComplexLineMatches.affine⟩

/-- Both remaining hypotheses are open. Only the realization
test has been reduced to dimension one. -/
theorem analyticZilberPink_iff_rationalPoints_of_lineMatches (h : ComplexLineMatches) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rationalPoints_of_varying h.varying

end
end ZilberPink.Coordinates
