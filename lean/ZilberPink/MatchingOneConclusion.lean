import ZilberPink.MatchingOneTest
import ZilberPink.MatchingOneAmplify
import ZilberPink.MatchingOneTranslate

/-!
# General affine matching from a single point on every punctured line

If all matches with full arithmetic targets form a countable
set, translate the line by a complex number outside the
difference set. The moving adjoint of the two translated
systems has no matching point. The argument needs the
one-point hypothesis universally, since the system changes.
-/

namespace ZilberPink.Coordinates

open Function Set AffinePrincipal
noncomputable section

private theorem avoid_differences {X : Type} {S : Set X} (hc : S.Countable) (u : X → ℂ) :
    ∃ a : ℂ, ∀ x ∈ S, ∀ y ∈ S, u x - u y ≠ a := by
  let T := (fun v : X × X => (u v.1 - u v.2).re) '' (S ×ˢ S)
  have hn : ¬ univ ⊆ T := fun h => not_countable_univ (α := ℝ) (((hc.prod hc).image _).mono h)
  obtain ⟨a,_,ha⟩ := not_subset.mp hn
  exact ⟨a,fun x hx y hy he => ha ⟨(x,y),⟨hx,hy⟩,congrArg Complex.re he⟩⟩

theorem OneArithmeticMatch.line (h : OneArithmeticMatch) : ComplexLineMatches := by
  intro p hp _ A V z hF _ _ _ ha
  apply (V.nonmeagre_arithmeticFullMatches_iff_fixed hF).mp
  intro hm
  have hc := V.countable_matches_of_meagre (dimension p hp).le hm
  obtain ⟨a,hne⟩ := avoid_differences hc (value p)
  obtain ⟨q,hq,f,g,hf,hdf,hg,hdg,he⟩ := exists_two_shifts p hp a
  let B := obj q hq
  let u := Classical.arbitrary B.X
  let R := WeightedVariation.pullback hf V
  let S := WeightedVariation.pullback hg V
  have hR : R.V.FullMonodromyLie B.smooth u :=
    (V.V.pullback_fullMonodromyLie_iff_of_dense hf hdf u).mpr (hF.at_point _)
  have hS : S.V.FullMonodromyLie B.smooth u :=
    (V.V.pullback_fullMonodromyLie_iff_of_dense hg hdg u).mpr (hF.at_point _)
  have hr : 1 < R.V.data.a (whole B.X) := by
    change 1 < (V.V.pullback hf).data.a (whole B.X)
    rw [(V.V.pullback_ranks hf A.smooth _).2,hf.imageClosure_whole hdf]
    exact ha
  obtain ⟨J,hJ,hk,ht,hd,hu,hv⟩ := R.exists_joint_match_test S u (dimension q hq) hR hS hr
  obtain ⟨x,hx⟩ := h.nonempty q hq J u hJ hk ht hd hu
  exact hne (g x) (hv hx).2 (f x) (hv hx).1 (he x)

theorem OneArithmeticMatch.affine (h : OneArithmeticMatch) : ComplexAffineMatches :=
  h.line.affine

theorem complexAffineMatches_iff_one : ComplexAffineMatches ↔ OneArithmeticMatch :=
  ⟨fun h => h.line.one,OneArithmeticMatch.affine⟩

theorem analyticZilberPink_iff_rationalPoints_of_oneMatch (h : OneArithmeticMatch) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rationalPoints_of_lineMatches h.line

end
end ZilberPink.Coordinates
