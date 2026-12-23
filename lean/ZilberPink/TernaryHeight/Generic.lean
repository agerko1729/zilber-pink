import ZilberPink.GenericFiberComparison
import ZilberPink.TernaryHeight.Bounds

/-!
# Arithmetic correspondences from a single generic fiber
-/

/-!
## Rational Hodge identifications from one generic fiber

Suppose a fiber of maximal orbit dimension is rationally
isomorphic to a fiber of a system with full period dimension.
Every fiber of the first system then occurs up to rational
isomorphism. The comparison point need not be generic.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open HodgeSum Set WeightedVariation
noncomputable section

variable {A B : ModelObj} {r : ℕ} {w : ℤ} {e : RationalChange r}

private theorem translate_match {a b : Fin r → ℤ} {Q P : Matrix (Fin r) (Fin r) ℚ}
    {C D R S F : Mat r} (hC : Polarized w a Q C) (hD : Polarized w b P D)
    (hF : Polarized w a Q F)
    (hRS : block R S ∈ realIdentityGroup (pointGroup w (Fin.append a b) (block C D)))
    (hf : ∀ p, step a F p = step a (R * C) p)
    (hm : e.TorusMatch w a C w b D) : e.TorusMatch w a F w b (S * D) := by
  have hS := hD.of_realIdentityGroup (joint_real_mem hC hD hRS).2
  have hh (p) : (block R S).mulVec '' step (Fin.append a b) (block C D) p =
      step (Fin.append a b) (block F (S * D)) p := by
    rw [show (block R S).mulVec '' step (Fin.append a b) (block C D) p =
      step (Fin.append a b) (block R S * block C D) p from (columnSpace_mul ..).symm, block_mul]
    ext l
    rw [mem_step, mem_step, hf]
  have hi := pointGroup_le_of_flag_orbit (rational_pointGroup _ _ _ (hC.block hD).basis) (hC.block hD)
    (hF.block hS) (torus_le_pointGroup _ _ _) (realIdentityGroup_subset hRS) hh
  intro t ht
  apply e.intertwines_joint_group hC.basis hD.basis hm
  rw [← torus_block _ _ _ hF.basis hS.basis]
  exact hi (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ (hF.block hS).basis ht))

variable (V : Variation A.M r) (W : Variation B.M r) (hw : V.weight = W.weight)
    {x : A.X} {y : B.X}

theorem orbitMatch_of_torusMatch (hv : V.weight = w) (hu : W.weight = w)
    (he : e.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H y y)) :
    OrbitMatch (A := A) (B := B) ⟨r, V, hv⟩ ⟨r, W, hu⟩ x y := by
  let U : WeightedVariation A.M w := ⟨r, V, hv⟩
  let T : WeightedVariation B.M w := ⟨r, W, hu⟩
  apply U.orbitMatch_marked_representation (A := A) (B := B) T (V.covers x) (W.covers y)
    (e.reverse.regularHom_act _)
  intro t ht
  change e.v * torusOperator W.weight W.label (W.H y y) t * e.l = torusOperator V.weight V.label (V.H x x) t
  rw [mul_assoc, ← he t ht, ← mul_assoc, e.vl, one_mul]

include hw in
/-- No arithmetic assumption on either model is needed here. -/
theorem matches_of_generic (hm : V.pointOrbitRank x = V.data.a (whole A.X))
    (he : e.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H y y))
    (hf : W.data.a (whole B.X) ≤ W.data.p (whole B.X)) (u : A.X) :
    ∃ (v : B.X) (k : RationalChange r), k.TorusMatch V.weight V.label (V.H u u) W.weight W.label (W.H v v) := by
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point u) (A.M.point x)
  have hc := V.transportedFrame_mem_hodgeDomain A.smooth γ
  have hg := V.genericGroup_eq_of_max A.smooth (V.group_of_max_orbit_smooth A.smooth (mem_univ x) hm)
  obtain ⟨_, R, hR, hr⟩ := hc
  rw [hg] at hR
  have hC := V.polarized _ _ (V.covers x)
  have hD := W.polarized _ _ (W.covers y)
  have hF := V.polarized_transportedFrame γ
  rw [← hw] at hD he
  obtain ⟨S, hS, hRS⟩ := exists_joint_real hC hD hR
  have ht := translate_match hC hD hF hRS hr he
  have hp := hD.of_realIdentityGroup hS
  rw [hw] at hS hp
  have hs := pointGroup_le _ _ _ (W.rational_genericGroup B.smooth y) (W.torus_subset_genericGroup y)
  have ho : S * W.H y y ∈ orbitFrames W.label (realIdentityGroup (W.genericGroup y)) (W.H y y) :=
    ⟨hp.basis, S, realIdentityGroup_mono hs hS, fun _ => rfl⟩
  obtain ⟨v, hv, _, _, j, _, hj⟩ := W.exists_submersive_translate y ho hf
  have hv' := W.polarized y v hv
  have ha := j.piece_image_of_step hp hv' (fun p => (columnSpace_mul ..).symm.trans (hj p))
  have h₁ : j.TorusMatch V.weight W.label (S * W.H y y) W.weight W.label (W.H y v) := by
    rw [hw]
    intro t _
    rw [← j.act_torusOperator hp.basis hv'.basis ha t, RationalChange.act, mul_assoc, j.vl, mul_one]
  let i := W.transition (W.covers v) hv
  have h₂ : i.TorusMatch W.weight W.label (W.H y v) W.weight W.label (W.H v v) := by
    intro t ht
    have hh := (W.near_chartRepresentation_transition (W.covers v) hv).self.2.2.2 t ht
    change i.act _ = _ at hh
    rw [← hh, RationalChange.act, mul_assoc, i.vl, mul_one]
  exact ⟨v, _, (h₂.mul (h₁.mul ht)).mul (V.torusMatch_transport γ)⟩

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Arithmetic special subvarieties on powers of a matched system

A generic match to a source of full period dimension gives local
analytic lifts along arbitrary regular pullbacks. If monodromy
accounts for the orbit dimension on the original base, descent
holds on the external square and thus on every power.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set ModelObj
noncomputable section
variable {A B C : ModelObj} {w : ℤ} {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

theorem PlotMatch.pullback_source (h : V.PlotMatch W) {f : C.X → A.X}
    (hf : C.M.RegularInCharts A.M f) : (pullback hf V).PlotMatch W := by
  intro x d g hg he
  exact h (f x) d (f ∘ g) (hf.preservesPlots hg) (congrArg f he)

theorem MatchedSource.pullback (h : V.MatchedSource) {f : C.X → A.X}
    (hf : C.M.RegularInCharts A.M f) : MatchedSource (A := C) (WeightedVariation.pullback hf V) := by
  obtain ⟨D, hd, U, hu, e⟩ := h
  exact ⟨D, hd, U, hu, e.pullback_source hf⟩

theorem OrbitMatch.matchedSource {x : A.X} {y : B.X} (h : V.OrbitMatch W x y)
    (hx : V.V.pointOrbitRank x = V.V.data.a (whole A.X)) (hw : W.MatchedSource) :
    V.MatchedSource := by
  obtain ⟨D, hd, U, a, b, hd', ha, hab⟩ := matchedSource_iff_generic.mp hw
  obtain ⟨t, ht⟩ := (hab.plots ha hd').points y
  exact matchedSource_iff_generic.mpr ⟨D, hd, U, x, t, hd', hx, h.trans ht⟩

private theorem moving_pullback (hm : V.V.OrbitFromMonodromy) {f : C.X → A.X}
    (hf : C.M.RegularInCharts A.M f) (he : hf.imageClosure (whole C.X) = whole A.X) :
    (V.V.pullback hf).OrbitFromMonodromy := by
  let x := Classical.arbitrary C.X
  have hi : A.M.regular_id.imageClosure (whole A.X) = whole A.X := by
    apply SetLike.coe_injective
    change closure (id '' univ) = univ
    simp
  refine ⟨x, ?_⟩
  rw [(V.V.pullback_ranks hf A.smooth _).2, he]
  exact (V.V.restrictedMonodromyRank_eq hf he x).symm.trans
    ((V.V.restrictedMonodromyRank_eq A.M.regular_id hi (f x)).trans (hm.at_point (f x)))

/-- Equality of orbit dimensions suffices on both factors. -/
theorem MatchedSource.product_specials (h : V.MatchedSource) (k : W.MatchedSource)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (hm : V.V.OrbitFromMonodromy) (hn : W.V.OrbitFromMonodromy) :
    (V.V.productSum W.V (W.weight.trans V.weight.symm)).ArithmeticSpecials (B := A.product B) := by
  let C := A.product B
  let f := A.M.regular_fst B.M
  let g := A.M.regular_snd B.M
  have hf : f.imageClosure (whole C.X) = whole A.X :=
    le_antisymm (le_whole _) fun x _ => subset_closure ⟨⟨x, Classical.arbitrary _⟩, mem_univ _, rfl⟩
  have hg : g.imageClosure (whole C.X) = whole B.X :=
    le_antisymm (le_whole _) fun x _ => subset_closure ⟨⟨Classical.arbitrary _, x⟩, mem_univ _, rfl⟩
  have h₁ := (k.pullback (C := C) g).plus (h.pullback (C := C) f)
  have h₂ := (moving_pullback (C := C) hn g hg).directSum (A := C) (moving_pullback (C := C) hm f hf)
    (W.weight.trans V.weight.symm)
  exact h₁.arithmetic (A.M.stableOverAlgebraics_segre B.M ha hb) h₂

theorem MatchedSource.square_specials (h : V.MatchedSource) (ha : A.M.StableOverAlgebraics)
    (hm : V.V.OrbitFromMonodromy) : PairDrop.SquareSpecials V :=
  h.product_specials h ha ha hm hm

end
end ZilberPink.Coordinates.WeightedVariation

namespace ZilberPink.Coordinates.SpinSweep.Preserves

open WeightedVariation
noncomputable section
variable {A B : ModelObj} {u w : ℤ} {V : WeightedVariation A.M u} {W : WeightedVariation A.M w}

theorem pullback (h : Preserves (B := A) V W) {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) :
    Preserves (B := B) (V.pullback hf) (W.pullback hf) :=
  ⟨h.represents.pullback hf, fun Y => ((V.V.pullback_ranks hf A.smooth Y).2.trans (h.orbit _)).trans
    (W.V.pullback_ranks hf A.smooth Y).2.symm⟩

theorem square_specials (h : Preserves (B := A) V W) (hs : PairDrop.SquareSpecials W) :
    PairDrop.SquareSpecials V :=
  ((h.pullback (B := A.product A) (A.M.regular_snd A.M)).plus
    (h.pullback (B := A.product A) (A.M.regular_fst A.M))).specials hs

end
end ZilberPink.Coordinates.SpinSweep.Preserves

/-!
## Arithmetic correspondence from one comparison fiber

Suppose monodromy contributes the full orbit dimension on the
first stable model and the period map has full orbit dimension
on the second. One rational identification at maximal rank on
the first model then gives a closed arithmetic correspondence
surjective over that model. A single integer clears the rational
identifications and their inverses on the whole correspondence.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open ModelObj WeightedVariation RationalAdvance Set
noncomputable section

variable {A B : ModelObj} {r : ℕ} (V : Variation A.M r) (W : Variation B.M r)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (hw : V.weight = W.weight) (hm : V.OrbitFromMonodromy)
    (hf : W.data.a (whole B.X) ≤ W.data.p (whole B.X))
    {x : A.X} {y : B.X} {e : RationalChange r}
    (hx : V.pointOrbitRank x = V.data.a (whole A.X))
    (he : e.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H y y))

include ha hb hw hm hf hx he in
theorem generic_correspondence :
    ∃ R : MatchedLocus (A := A) (B := B) V W, ∀ u : A.X, ∃ v : B.X, ⟨u, v⟩ ∈ R.locus := by
  let U : WeightedVariation A.M V.weight := ⟨r, V, rfl⟩
  let T : WeightedVariation B.M V.weight := ⟨r, W, hw.symm⟩
  have hT : T.MatchedSource (A := B) := (FillingSource.self (U := T) hb hf).matched
  have hU : U.MatchedSource (A := A) := (orbitMatch_of_torusMatch V W rfl hw.symm he).matchedSource hx hT
  have hs := hU.product_specials hT ha hb hm (W.orbitFromMonodromy_of_filling hf)
  obtain ⟨b, S, hb', hc, hd, hS, hi⟩ := bounded_relation V W hw hs (matches_of_generic V W hw hx he hf)
  exact ⟨⟨hw, b, hb', S, hc, hd, hi⟩, hS⟩

include ha hb in
theorem MatchedLocus.height_of_surjective (R : MatchedLocus (A := A) (B := B) V W)
    (hR : ∀ u : A.X, ∃ v : B.X, ⟨u, v⟩ ∈ R.locus) (hW : W.HasHeightComparison) :
    V.HasHeightComparison := by
  have hc : (A.product B).M.StableOverAlgebraics := A.M.stableOverAlgebraics_segre B.M ha hb
  have ht := hW.pullback_equivariant (A := A.product B) (A.M.regular_snd B.M) hc hb
    (fun σ z => congrArg ProjectiveModel.Product.snd (A.M.act_segre B.M ha hb σ z))
  obtain ⟨N, hN⟩ := R.exponent ha hb ht
  refine (heightComparison_iff (B := A) V ha).mpr ⟨N, fun Y hY => hN Y hY ?_⟩
  intro u hu
  obtain ⟨v, hv⟩ := hR u
  exact subset_closure ⟨hu, ⟨⟨u, v⟩, hv, rfl⟩⟩

include ha hb hw hm hf hx he in
/-- The height comparison on the second model transfers through
one generic rational Hodge isomorphism. -/
theorem height_of_generic_match (hW : W.HasHeightComparison) : V.HasHeightComparison := by
  obtain ⟨R, hR⟩ := generic_correspondence V W ha hb hw hm hf hx he
  exact MatchedLocus.height_of_surjective V W ha hb R hR hW

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Isotropic ternary decompositions at one generic fiber

A rational decomposition at a fiber of maximal orbit rank gives
one at every fiber. No monodromy assumption is required for
this propagation or for height comparison. Arithmetic descent
requires the additional orbit condition below.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open ModelObj WeightedVariation Legendre Legendre.Factors Fuchsian.SpinSquare
open Fuchsian.SpinSquare.Dimension
noncomputable section

private abbrev P : WeightedVariation line.M 0 := ⟨3, prototype, prototype_weight⟩

theorem prototype_power_filling (n : ℕ) :
    (origin.joint line P n).V.data.a (whole (origin.power line n).X) ≤
      (origin.joint line P n).V.data.p (whole (origin.power line n).X) := by
  have h : P.V.data.a (whole line.X) ≤ P.V.data.p (whole line.X) := by
    change prototype.data.a (whole line.X) ≤ prototype.data.p (whole line.X)
    have hp := prototype_positive
    have hd := prototype.domain_le_one_three (whole line.X)
    omega
  induction n with
  | zero =>
    let T := (origin.joint line P 0).V
    obtain ⟨x, _, hx⟩ := (T.domain_isGreatest (whole _)).1
    have hz : T.pointOrbitRank x = 0 := Filtered.rank_eq_zero_of_le fun X _ => by
      rw [Subsingleton.elim (α := Mat 0) X 0]
      exact Submodule.zero_mem _
    rw [← hx, hz]
    exact Int.natCast_nonneg _
  | succ n ih =>
    let A := origin.power line n
    let U := origin.joint line P n
    let hw := P.weight.trans U.weight.symm
    rw [origin.joint_succ]
    change (U.V.productSum P.V hw).data.a (whole (A.product line).X) ≤
      (U.V.productSum P.V hw).data.p (whole (A.product line).X)
    erw [Variation.productSum_period]
    refine (U.V.productSum_domain_le (A := A) (B := line) P.V hw _).trans ?_
    exact add_le_add ((U.V.domain_mono (le_whole _)).trans ih) ((P.V.domain_mono (le_whole _)).trans h)

private theorem isotropic_of_splitForm {Q : Matrix (Fin 3) (Fin 3) ℚ} (h : SplitForm Q) : Isotropic Q := by
  obtain ⟨c, _, he⟩ := h
  have hz := he ![1, 0, 0]
  simp [pairing, quad, Fin.sum_univ_three] at hz
  refine ⟨![1, 0, 0], fun h => ?_, ?_⟩
  · have he := congrFun h 0
    norm_num at he
  simpa [qpair, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hz

private theorem prototype_split (x : line.X) : SplitFiber (A := line) P x := by
  have h : SplitTernary (S := line) P := by
    change SplitTernary (S := line) ⟨3, prototype, prototype_weight⟩
    rw [← prototype_eq]
    exact elliptic_split (S := line) FlagJets.Recenter.LegendreSquare.split (by rw [usual_period]; decide)
  have hp : 0 < P.V.data.p (whole line.X) := prototype_positive
  obtain ⟨V, hw, he, z, D, hi⟩ := h
  rw [he] at hp ⊢
  let e := D.marking x
  have hb := D.polarized_marking (V.mem_connectedPatch x)
  rw [hw] at hb
  let F : Frame := ⟨_, _, _, hb, shape_of_adjacent hb (V.adjacent_of_positive_period hp)⟩
  have hm := e.torusMatch_mul 0 V.label (V.polarized x x (V.covers x)).basis
  refine ⟨1, fun _ => F, fun _ => MTQuotient.ofChange e, ⟨fun _ => hm, fun _ => hm.inv, ?_⟩,
    fun _ => isotropic_of_splitForm hi⟩
  rw [Fin.sum_univ_one]
  exact e.vl

variable {A B : ModelObj} {r : ℕ} {V : Variation A.M r} {W : Variation B.M r}
    {x : A.X} {y : B.X} {e : RationalChange r}

private theorem splits_of_match (hv : V.weight = 0) (hw : W.weight = 0)
    (he : e.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H y y))
    (h : SplitFiber (A := B) ⟨r, W, hw⟩ y) : SplitFiber (A := A) ⟨r, V, hv⟩ x := by
  rw [hv, hw] at he
  obtain ⟨k, F, T, hs, hi⟩ := h
  let R := MTQuotient.ofChange e
  refine ⟨k, F, fun i => (T i).comp R, ⟨?_, ?_, ?_⟩, hi⟩
  · intro i t ht
    change ((T i).q * e.l) * _ = _ * ((T i).q * e.l)
    erw [Matrix.mul_assoc, he t ht, ← Matrix.mul_assoc, hs.proj i t ht, Matrix.mul_assoc]
  · intro i t ht
    change (e.v * (T i).sectionMap) * _ = _ * (e.v * (T i).sectionMap)
    have hh := he.inv t ht
    change e.v * _ = _ * e.v at hh
    erw [Matrix.mul_assoc, hs.lift i t ht, ← Matrix.mul_assoc, hh, Matrix.mul_assoc]
  · change ∑ i, (e.v * (T i).sectionMap) * ((T i).q * e.l) = 1
    have hh (i) : (e.v * (T i).sectionMap) * ((T i).q * e.l) =
        e.v * ((T i).sectionMap * (T i).q) * e.l := by simp only [Matrix.mul_assoc]
    simp_rw [hh]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hs.total, Matrix.mul_one, e.vl]

variable {U : WeightedVariation A.M 0}
    (hx : U.V.pointOrbitRank x = U.V.data.a (whole A.X)) (hs : SplitFiber (A := A) U x)
include hx hs

theorem split_of_generic (u : A.X) : SplitFiber (A := A) U u := by
  obtain ⟨T, hw, he, h⟩ := splitFiber_match hs
  obtain ⟨y, e, hm⟩ := h x hs
  have hf := prototype_power_filling (U.r / 3)
  change origin.joint line P _ = _ at he
  rw [he] at hf
  obtain ⟨v, k, hk⟩ := matches_of_generic (B := origin.power line (U.r / 3)) U.V T
    (U.weight.trans hw.symm) hx hm hf u
  have ht := SplitFiber.joint origin (U.r / 3) prototype_split v
  rw [he] at ht
  exact splits_of_match U.weight hw hk ht

theorem generic_split_height_powers (ha : A.M.StableOverAlgebraics) : A.HeightPowers U :=
  split_height_powers ha (split_of_generic hx hs)

theorem generic_split_matched : MatchedSource (A := A) U := by
  obtain ⟨T, hw, he, h⟩ := splitFiber_match hs
  obtain ⟨y, e, hm⟩ := h x hs
  have hf := prototype_power_filling (U.r / 3)
  change origin.joint line P _ = _ at he
  rw [he] at hf
  exact matchedSource_iff_generic.mpr ⟨origin.power line (U.r / 3),
    origin.power_stable line origin_stable stable_line _, ⟨_, T, hw⟩, x, y, hf, hx,
    orbitMatch_of_torusMatch U.V T U.weight hw hm⟩

theorem generic_split_correspondence (ha : A.M.StableOverAlgebraics) (hV : U.V.OrbitFromMonodromy) :
    let B := origin.power line (U.r / 3)
    ∃ (T : Variation B.M U.r) (hw : T.weight = 0),
      origin.joint line ⟨3, prototype, prototype_weight⟩ (U.r / 3) = ⟨U.r, T, hw⟩ ∧
      ∃ R : MatchedLocus (A := A) (B := B) U.V T, ∀ u : A.X, ∃ v : B.X, ⟨u, v⟩ ∈ R.locus := by
  intro B
  obtain ⟨T, hw, he, h⟩ := splitFiber_match hs
  obtain ⟨y, e, hm⟩ := h x hs
  have hf := prototype_power_filling (U.r / 3)
  change origin.joint line P _ = _ at he
  rw [he] at hf
  exact ⟨T, hw, he, generic_correspondence (B := B) U.V T ha
    (origin.power_stable line origin_stable stable_line _) (U.weight.trans hw.symm) hV hf hx hm⟩

end
end ZilberPink.Coordinates.TernaryHeight
