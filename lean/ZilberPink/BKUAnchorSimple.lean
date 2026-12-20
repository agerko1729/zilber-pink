import ZilberPink.BKUAnchorSimpleIdeal
import ZilberPink.BKUAnchorSimplePoint
import ZilberPink.BKUAnchorSimpleRank
import ZilberPink.BKUAnchorSpecials

/-!
# Positive-period descent with simple rational monodromy

If the arithmetic envelope has full orbit dimension, the monodromy
Lie algebra of the smooth piece is an ideal of ambient monodromy.
Positive period dimension excludes the zero ideal. If the ambient
algebra has no nonzero proper rational ideal, the piece thus has
the same monodromy Lie algebra and attains the ambient orbit rank.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem lie_monodromy_ne_bot_of_period_pos (z : B.X) (hp : 0 < V.data.p (whole B.X)) :
    lieSpace (V.rational_algebraicMonodromy z) ≠ ⊥ := by
  intro h
  have hc : (id '' V.algebraicMonodromy z).Finite := by
    apply (V.rational_algebraicMonodromy z).finite_image_of_exp
    intro T _ X hX
    have hx : X = 0 := h.le hX
    rw [hx,NormedSpace.exp_zero,mul_one]
  rw [image_id] at hc
  have hi : Function.Injective (RationalChange.l : RationalChange r → Mat r) :=
    fun _ _ he => RationalChange.eq_of_left_eq he
  apply hp.ne' (V.period_eq_zero_of_finite_monodromy_smooth B.smooth (z := z) ?_)
  exact (hc.preimage hi.injOn).subset fun _ he => mem_matrixClosure _ he

theorem pullback_lie_eq_of_normalizes {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (y : A.X)
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy (f y))))
    (hp : 0 < (V.pullback hf).data.p (whole A.X))
    (hn : V.genericGroup (f y) ⊆ normalizer (lieSpace ((V.pullback hf).rational_algebraicMonodromy y))) :
    lieSpace ((V.pullback hf).rational_algebraicMonodromy y) = lieSpace (V.rational_algebraicMonodromy (f y)) := by
  let W := V.pullback hf
  let H := W.rational_algebraicMonodromy y
  let G := V.rational_algebraicMonodromy (f y)
  have hle : lieSpace H ≤ lieSpace G := lieSpace_mono H G (matrixClosure_le _ G
    fun _ he => mem_matrixClosure _ (V.pullback_monodromyGroup_le hf y he))
  have hr := GradingLie.rational_lie H
  have hh := (V.lie_algebraicMonodromy_le B.smooth (f y)).trans
    (lieSpace_mono (V.rational_genericGroup B.smooth (f y)) (rational_normalizer hr) hn)
  exact (hs _ hr hle (fun _ hX => lie_normalizer_iff.mp (hh hX))).resolve_left
    (W.lie_monodromy_ne_bot_of_period_pos y hp)

variable (hb : B.M.StableOverAlgebraics) {z : B.X}
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z))) {Y : Subvariety B.X}

include hs in
theorem piece_monodromy_eq_of_simple (hp : 0 < V.data.p Y)
    (he : V.data.a (hb.envelope Y) = V.data.a (whole B.X)) (y : (AnchorSpread.piece B Y).B.X) :
    lieSpace ((V.pullback (AnchorSpread.piece B Y).regular).rational_algebraicMonodromy y) =
      lieSpace (V.rational_algebraicMonodromy ((AnchorSpread.piece B Y).val y)) := by
  let P := AnchorSpread.piece B Y
  have hc : P.regular.imageClosure (whole P.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = _
    rw [image_univ,P.closure_range]
  apply V.pullback_lie_eq_of_normalizes P.regular y (V.noProperRationalIdeal_at hs _) _
    (V.genericGroup_normalizes_piece_of_envelope hb y he)
  rwa [V.pullback_period P.regular B.smooth _,hc]

include hs in
theorem domain_eq_whole_of_simple (hp : 0 < V.data.p Y)
    (he : V.data.a (hb.envelope Y) = V.data.a (whole B.X)) :
    V.data.a Y = V.data.a (whole B.X) := by
  let P := AnchorSpread.piece B Y
  let W := V.pullback P.regular
  obtain ⟨y,_,hy,hm⟩ := V.exists_generic_piece_mark hb P
  rw [← hy, V.pointOrbitRank_eq_iff_monodromy_le, ← V.piece_monodromy_eq_of_simple hb hs hp he y]
  exact (W.pointOrbitRank_eq_iff_monodromy_le y).mp
    (W.orbit_of_max_group_smooth P.B.smooth (Y := whole P.B.X) (mem_univ y) hm)

include hb hs in
/-- Every subvariety of positive period dimension with a strict orbit
drop lies in an arithmetic proper special subvariety. -/
theorem exists_defined_pathSpecial_of_simple (hp : 0 < V.data.p Y) (ha : V.data.a Y < V.data.a (whole B.X)) :
    ∃ Z ∈ V.pathSpecial, Y ≤ Z ∧ Z ≠ whole B.X ∧ Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  obtain ⟨Z,hZ,hle,hg⟩ := Data.exists_special (V.data_bounds B.smooth) (hb.envelope Y)
  rw [← V.pathSpecial_eq_smooth B.smooth] at hZ
  refine ⟨Z,hZ,(hb.le_envelope Y).trans hle,?_,
    V.pathSpecial_defined_of_arithmetic_subvariety hb hZ hle (hb.envelope_defined Y)⟩
  intro he
  exact ha.ne (V.domain_eq_whole_of_simple hb hs hp
    ((V.domain_eq_smooth B.smooth hle hg.symm).trans (congrArg V.data.a he)))

include hb hs in
theorem maximal_pathSpecial_defined_of_simple (hY : Y ∈ maximalMembers (V.pathSpecial \ {whole B.X}))
    (hp : 0 < V.data.p Y) : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) := by
  have h := hY.1.1
  rw [V.pathSpecial_eq_smooth B.smooth] at h
  have ha := V.domain_lt_of_special_smooth B.smooth h (lt_of_le_of_ne (le_whole Y) hY.1.2)
  obtain ⟨Z,hZ,hle,hn,hd⟩ := V.exists_defined_pathSpecial_of_simple hb hs hp ha
  have he : Y = Z := hle.eq_or_lt.resolve_right (hY.2 Z ⟨hZ,hn⟩)
  rwa [he]

end
end ZilberPink.Coordinates.Variation
