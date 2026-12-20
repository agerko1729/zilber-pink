import ZilberPink.FrozenOneRank
import ZilberPink.ZFAxis
import ZilberPink.ABABlock

/-!
# Omitting a factor with trivial monodromy

When the first factor has full monodromy, all its generic
infinitesimal directions act independently of a frozen
factor. Intersecting the independent directions in a triple
then gives a global comparison of the two remaining factors.
-/

namespace ZilberPink.Coordinates.MovingField

open Set HodgeSum WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (T U C : WeightedVariation B.M w) {z : B.X}

theorem left : (T.plus U).V.LocalHodgeRepresentation T.V :=
  (T.V.directSum_quotient_left U.V (T.weight.trans U.weight.symm)).representation

theorem right : (T.plus U).V.LocalHodgeRepresentation U.V :=
  (T.V.directSum_quotient_right U.V (T.weight.trans U.weight.symm)).representation

private theorem lie_left (x : B.X) (hc : ∀ γ : Path (B.M.point x) (B.M.point x), (C.V.transportChange γ).l = 1)
    {A : Mat T.r} (hA : A ∈ lie (T.V.algebraicMonodromy x)) :
    block A (0 : Mat C.r) ∈ lie ((T.plus C).V.algebraicMonodromy x) := by
  let J := T.V.directSum C.V (T.weight.trans C.weight.symm)
  have hh : MapsTo (fun A => block A (1 : Mat C.r)) (T.V.algebraicMonodromy x) (J.algebraicMonodromy x) := by
    apply block_one_closure (J.rational_algebraicMonodromy x)
    rintro _ ⟨γ,rfl⟩
    have h := mem_matrixClosure (J.monodromyGroup x) (show J.transportChange γ ∈ J.monodromyGroup x from ⟨γ,rfl⟩)
    rwa [show (J.transportChange γ).l = _ from T.V.directSum_transport C.V _ γ, hc] at h
  obtain ⟨f,hf,hg,hd⟩ := hA
  refine ⟨fun t => block (f t) 1, by change block (f 0) 1 = (1 : Mat (T.r+C.r)); rw [hf,block_one], hg.mono fun _ ht => hh ht, ?_⟩
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp only [block_ll]; exact hd _ _
  · simp only [block_lr]; exact ⟨analyticAt_const, deriv_const ..⟩
  · simp only [block_rl]; exact ⟨analyticAt_const, deriv_const ..⟩
  · simp only [block_rr]; exact ⟨analyticAt_const, deriv_const ..⟩

theorem axis (h : T.V.FullMonodromyLie B.smooth z) (x : B.X)
    (hc : ∀ γ : Path (B.M.point x) (B.M.point x), (C.V.transportChange γ).l = 1)
    (hm : (T.plus C).V.pointOrbitRank x = (T.plus C).V.data.a (whole B.X)) :
    T.V.pointLieSpace x ≤ PairGain.axisLeft T C x := by
  let J := (T.plus C).V
  have hx : x ∈ (whole B.X : Set B.X) := mem_univ x
  have ht := (left T C).max_of_max B.smooth hx hm
  have he := T.V.genericGroup_eq_of_max B.smooth (T.V.group_of_max_orbit_smooth B.smooth hx ht)
  have he' := J.genericGroup_eq_of_max B.smooth (J.group_of_max_orbit_smooth B.smooth hx hm)
  have hv := lieSpace_mono (T.V.rational_genericGroup B.smooth x) (T.V.rational_algebraicMonodromy x) (h.generic_le_at x)
  intro A hA
  apply (PairGain.mem_left T C x A).mpr
  change block A 0 ∈ lie (J.markedGroup x x)
  rw [← he']
  apply J.lie_algebraicMonodromy_le B.smooth x
  apply lie_left T C x hc
  apply hv
  change A ∈ lie (T.V.genericGroup x)
  rwa [he]

theorem generic_gain (h : T.V.FullMonodromyLie B.smooth z)
    (hc : ∀ x (γ : Path (B.M.point x) (B.M.point x)), (C.V.transportChange γ).l = 1) :
    (T.plus (U.plus C)).V.data.a (whole B.X) - (U.plus C).V.data.a (whole B.X) =
      (T.plus U).V.data.a (whole B.X) - U.V.data.a (whole B.X) := by
  obtain ⟨x,hx,he⟩ := ((T.plus (U.plus C)).V.domain_isGreatest (whole B.X)).1
  have hl := left T (U.plus C)
  have hr := right T (U.plus C)
  have ht := (representation_pair hl (hr.trans (left U C))).max_of_max B.smooth hx he
  have hi := (representation_pair hl (hr.trans (right U C))).max_of_max B.smooth hx he
  have hc' := hr.max_of_max B.smooth hx he
  have hu := (left U C).max_of_max B.smooth hx hc'
  have ha := axis T C h x (hc x) hi
  have hk : PairGain.restriction T U x ≤ PairGain.restriction T C x := by
    intro A hA
    exact ⟨hA.1,ha (PairGain.project_first T U x ((PairGain.mem_left T U x A).mp hA.2))⟩
  have hh := PairGain.rank_restriction T (U.plus C) x
  rw [PairGain.restriction_plus,inf_eq_left.mpr hk,← PairGain.rank_restriction,he,hc',ht,hu] at hh
  exact hh

theorem omit_frozen (h : T.V.FullMonodromyLie B.smooth z)
    (hc : ∀ x (γ : Path (B.M.point x) (B.M.point x)), (C.V.transportChange γ).l = 1)
    (ha : (T.plus (U.plus C)).V.data.a (whole B.X) ≤ (U.plus C).V.data.a (whole B.X)) (Y : Subvariety B.X) :
    (T.plus U).V.data.a Y = U.V.data.a Y := by
  have he := generic_gain T U C h hc
  have hi := (right T U).increment B.smooth (le_whole Y)
  have hl := (right T U).orbit_le Y
  omega

end
end ZilberPink.Coordinates.MovingField
