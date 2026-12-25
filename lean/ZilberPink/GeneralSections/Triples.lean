import ZilberPink.DisjointCuspTests
import ZilberPink.GeneralSections.Pairs
import ZilberPink.Isolation.Projections
import ZilberPink.MovingPeriods.Regularity

/-!
# Triples on a curve and stationary summands

Fixing one coordinate in a joint rank locus costs at most the dimension
of the base. The two other projections then have dimensions summing
to at least twice that dimension minus three. Two rank losses of at
least two in the frozen system would violate this bound.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set WeightedVariation ModelConjugation
open private Variation.frozenPair_lower from ZilberPink.Geometric.Families
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
local notation "E" => whole B.X
local notation "D" => ModelObj.product (B.product B) B
local notation "J" => externalPair (A := B.product B) (B := B) (W.externalPair (A := B) (B := B) W) W

/-- Each distinct triple lies on a member of ambient codimension at most
three where it realizes the generic orbit rank of the external sum. -/
def TripleSection (C : Subvariety B.X) : Prop :=
  ∀ u ∈ (C : Set B.X), ∀ x ∈ (C : Set B.X), ∀ y ∈ (C : Set B.X), u ≠ x → u ≠ y → x ≠ y →
    ∃ T : Subvariety ((B.product B).product B).X,
      let z : ((B.product B).product B).X := ⟨Secants.pair B u x, y⟩
      z ∈ (T : Set ((B.product B).product B).X) ∧
        (J).V.data.a T = (J).V.pointOrbitRank z ∧ 3 * sdim E - 3 ≤ sdim T

variable {W} {C : Subvariety B.X} {u x y : B.X}

private theorem TripleSection.divisor (hs : TripleSection (B := B) W C)
    (hu : u ∈ (C : Set B.X)) (hx : x ∈ (C : Set B.X)) (hy : y ∈ (C : Set B.X))
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    ∃ Z : Subvariety B.X, sdim E - 1 ≤ sdim Z ∧
      ((x ∈ (Z : Set B.X) ∧ (W.V.frozenPair u).data.a Z ≤ (W.V.frozenPair u).pointOrbitRank x) ∨
       (y ∈ (Z : Set B.X) ∧ (W.V.frozenPair u).data.a Z ≤ (W.V.frozenPair u).pointOrbitRank y)) := by
  obtain ⟨T, hz, he, hdim⟩ := hs u hu x hx y hy hux huy hxy
  let z : (D).X := ⟨Secants.pair B u x, y⟩
  let p := (B.product B).M.regular_fst B.M
  let f : (D).M.RegularInCharts B.M (fun t => t.fst.fst) := (B.M.regular_fst B.M).comp p
  let g : (D).M.RegularInCharts B.M (fun t => t.fst.snd) := (B.M.regular_snd B.M).comp p
  let h : (D).M.RegularInCharts B.M (fun t => t.snd) := (B.product B).M.regular_snd B.M
  let U := pullback f W
  let V := pullback g W
  let R := pullback h W
  let L := (U.plus V).plus R
  have hm : L.V.pointOrbitRank z = L.V.data.a T := by
    refine le_antisymm ((L.V.domain_isGreatest T).2 ⟨z, hz, rfl⟩) ?_
    obtain ⟨t, ht, et⟩ := (L.V.domain_isGreatest T).1
    rw [←et]
    exact (((J).V.domain_isGreatest T).2 ⟨t, ht, rfl⟩).trans_eq he
  letI := (D).M.noetherian
  obtain ⟨A, hA, hAz⟩ := exists_maximal_inside (f.closed_fiberIn T u)
    (show point z ∈ inside _ from singleton_subset_iff.mpr ⟨hz, rfl⟩)
  have hz' : z ∈ (A : Set (D).X) := hAz rfl
  have hAT : A ≤ T := hA.1.trans inter_subset_left
  have hu' (t : (D).X) (ht : t ∈ (A : Set (D).X)) : t.fst.fst = u := (hA.1 ht).2
  have rank {q : (D).X → B.X} (hq : (D).M.RegularInCharts B.M q)
      (hl : L.V.LocalHodgeRepresentation (U.plus (pullback hq W)).V)
      (F : Subvariety (D).X) (hF : F ≤ A) :
      (W.V.frozenPair u).data.a (hq.imageClosure F) ≤ (W.V.frozenPair u).pointOrbitRank (q z) := by
    let N := (U.plus (pullback hq W)).V
    have ha : N.pointOrbitRank z = N.data.a T := hl.max_of_max (D).smooth hz hm
    let M := W.V.frozenPair u
    rw [←(M.pullback_ranks hq B.smooth F).2]
    obtain ⟨t, ht, et⟩ := ((M.pullback hq).domain_isGreatest F).1
    have hh : (M.pullback hq).pointOrbitRank t = N.pointOrbitRank t := by
      change (W.V.frozenPair u).pointOrbitRank (q t) =
        (W.V.frozenPair t.fst.fst).pointOrbitRank (q t)
      rw [hu' t (hF ht)]
    exact et.symm.le.trans (hh.le.trans (((N.domain_isGreatest T).2 ⟨t, hAT (hF ht), rfl⟩).trans_eq ha.symm))
  obtain ⟨F, hF, hFz⟩ := exists_maximal_inside (g.closed_fiberIn A x)
    (show point z ∈ inside _ from singleton_subset_iff.mpr ⟨hz', rfl⟩)
  have hFA : F ≤ A := hF.1.trans inter_subset_left
  have hh := h.sdim_imageClosure_eq_of_injOn F (fun t ht v hv e =>
    ProjectiveModel.Product.ext (ProjectiveModel.Product.ext
      ((hu' t (hFA ht)).trans (hu' v (hFA hv)).symm) ((hF.1 ht).2.trans (hF.1 hv).2.symm)) e)
  have hl := MovingField.left (U.plus V) R
  by_cases hbig : sdim E - 1 ≤ sdim (g.imageClosure A)
  · exact ⟨_, hbig, .inl ⟨subset_closure ⟨z, hz', rfl⟩, rank g hl A le_rfl⟩⟩
  refine ⟨h.imageClosure F, ?_, .inr ⟨subset_closure ⟨z, hFz rfl, rfl⟩,
    rank h (representation_pair (hl.trans (MovingField.left U V))
      (MovingField.right (U.plus V) R)) F hFA⟩⟩
  have h₁ := f.fiber_dim hA
  have h₂ := g.fiber_dim hF
  have h₃ := (sdim_strictMono B.smooth.1).monotone (le_whole (f.imageClosure T))
  omega

private theorem moving_loss {Z : Subvariety B.X}
    (h : (W.V.frozenPair u).data.a Z < (W.V.frozenPair u).data.a E - 1) :
    W.V.restrictedMonodromyRank Z < W.V.restrictedMonodromyRank E - 1 := by
  have hl := Variation.frozenPair_lower W.V u Z
  rw [Variation.moving_rank_whole (B := B) W.V u]
  rw [W.V.frozenPair_moving_rank (B := B) u] at h
  omega

/-- Off the anchor, at most one point loses two orbit dimensions.
It suffices that divisors lose at most one monodromy orbit dimension. -/
theorem TripleSection.off_anchor (hs : TripleSection (B := B) W C) (hu : u ∈ (C : Set B.X))
    (hm : ∀ Y, sdim E - 1 ≤ sdim Y → W.V.restrictedMonodromyRank E - 1 ≤ W.V.restrictedMonodromyRank Y) :
    {x ∈ (C : Set B.X) | u ≠ x ∧
      (W.V.frozenPair u).pointOrbitRank x < (W.V.frozenPair u).data.a E - 1}.Subsingleton := by
  rintro x ⟨hx, hux, dx⟩ y ⟨hy, huy, dy⟩
  by_contra hxy
  obtain ⟨Z, hd, h | h⟩ := hs.divisor hu hx hy hux huy hxy
  · exact (moving_loss (h.2.trans_lt dx)).not_ge (hm Z hd)
  exact (moving_loss (h.2.trans_lt dy)).not_ge (hm Z hd)

/-- If only finitely many divisors violate the moving dimension test,
there is a finite set independent of the anchor. Outside that set and
the anchor there is at most one further strict drop relative to the curve. -/
theorem TripleSection.uniform (hs : TripleSection (B := B) W C) (hd : sdim C ≤ 1)
    (hm : {Y : Subvariety B.X | sdim E - 1 ≤ sdim Y ∧
      W.V.restrictedMonodromyRank Y < W.V.restrictedMonodromyRank E - 1}.Finite) :
    ∃ F : Set B.X, F.Finite ∧ ∀ u ∈ (C : Set B.X), {x ∈ (C : Set B.X) | u ≠ x ∧ x ∉ F ∧
      (W.V.frozenPair u).pointOrbitRank x < (W.V.frozenPair u).data.a C - 1}.Subsingleton := by
  let S := {Y : Subvariety B.X | sdim E - 1 ≤ sdim Y ∧
      W.V.restrictedMonodromyRank Y < W.V.restrictedMonodromyRank E - 1 ∧ ¬C ≤ Y}
  have hS : S.Finite := hm.subset (fun _ h => ⟨h.1, h.2.1⟩)
  let F := ⋃ Y ∈ S, (C : Set B.X) ∩ (Y : Set B.X)
  have hF : F.Finite := hS.biUnion (fun Y hY => B.M.finite_proper_curve hd
    (C.isClosed.inter Y.isClosed) inter_subset_left (fun h => hY.2.2 (h.trans inter_subset_right)))
  refine ⟨F, hF, ?_⟩
  rintro u hu x ⟨hx, hux, hx', dx⟩ y ⟨hy, huy, hy', dy⟩
  by_contra hxy
  obtain ⟨Z, hd', h⟩ := hs.divisor hu hx hy hux huy hxy
  have hZ : (W.V.frozenPair u).data.a Z < (W.V.frozenPair u).data.a C - 1 :=
    h.elim (fun v => v.2.trans_lt dx) (fun v => v.2.trans_lt dy)
  have he : Z ∈ S := ⟨hd', moving_loss (hZ.trans_le
    (sub_le_sub_right ((W.V.frozenPair u).domain_mono (le_whole C)) 1)),
    fun e => by have := (W.V.frozenPair u).domain_mono e; omega⟩
  rcases h with h | h
  · exact hx' (mem_iUnion₂.mpr ⟨Z, he, hx, h.1⟩)
  exact hy' (mem_iUnion₂.mpr ⟨Z, he, hy, h.1⟩)

theorem TripleSection.finite_of_divisors (hs : TripleSection (B := B) W C) (hd : sdim C ≤ 1)
    (hm : {Y : Subvariety B.X | sdim E - 1 ≤ sdim Y ∧
      W.V.restrictedMonodromyRank Y < W.V.restrictedMonodromyRank E - 1}.Finite)
    (A : WeightedVariation B.M w) (hA : A.V.data.p E = 0) :
    (optima (W.plus A).V.data.e (inside (C : Set B.X))).Finite := by
  by_cases hd' : sdim C = 1
  swap
  · exact Legendre.DisjointCusp.finite_of_dim_lt_one _ (by omega)
  obtain ⟨S, hS, he⟩ := hs.uniform hd hm
  have h (u : B.X) (hu : u ∈ (C : Set B.X)) :
      (optima (W.V.frozenPair u).data.e (inside (C : Set B.X))).Finite := by
    apply (Legendre.DisjointCusp.curve_iff _ C hd).mpr
    apply ((hS.union (he u hu).finite).insert u).subset
    rintro x ⟨hx, ht⟩
    by_cases hux : u = x
    · exact .inl hux.symm
    rw [Variation.source_defect_sdim, hd'] at ht
    exact .inr ((em (x ∈ S)).imp_right (fun hv => ⟨hx, hux, hv, ht⟩))
  exact finite_of_frozen_fibers A hA h

/-- With full moving period dimension the generic fiber inequality
leaves only finitely many divisors to exclude. -/
theorem TripleSection.of_full_moving (hs : TripleSection (B := B) W C) (hd : sdim C ≤ 1)
    (hm : W.V.restrictedMonodromyRank E ≤ W.V.data.p E)
    (A : WeightedVariation B.M w) (hA : A.V.data.p E = 0) :
    (optima (W.plus A).V.data.e (inside (C : Set B.X))).Finite := by
  letI := B.M.noetherian
  obtain ⟨U, ho, ⟨x, hx⟩, hb⟩ := W.V.exists_open_fiber_bound B.smooth
  refine hs.finite_of_divisors hd ((finite_maximalMembers_inside ho.isClosed_compl).subset ?_) A hA
  rintro Y ⟨hY, ht⟩
  refine ⟨fun y hy hu => ?_, fun T hT hl => ?_⟩
  · have h := hb Y ⟨y, hy, hu⟩
    have hr := (W.V.restrictedMonodromyRank_bounds Y).1
    omega
  have he : T ≠ E := by rintro rfl; exact hT (mem_univ x) hx
  have h₁ := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole T) he)
  have h₂ := sdim_strictMono B.smooth.1 hl
  omega

open private finite_divisors from ZilberPink.GeneralSections.Pairs in
/-- If each detecting period has dimension at least two, only finitely
many divisors are contracted by any one of the detectors. -/
theorem TripleSection.of_large_factors (hs : TripleSection (B := B) W C) (hd : sdim C ≤ 1)
    {I : Type} [Finite I] {s : I → ℕ} (L : ∀ i, Variation B.M (s i))
    {z : B.X} (hP : W.V.DetectsMonodromy (B := B) z (fun Y => ∀ i, 0 < (L i).data.p Y))
    (hp : ∀ i, 2 ≤ (L i).data.p E)
    (A : WeightedVariation B.M w) (hA : A.V.data.p E = 0) :
    (optima (W.plus A).V.data.e (inside (C : Set B.X))).Finite := by
  have hf := finite_iUnion fun i => OrbitLoss.finite_contracted_divisors (B := B) (L i) (hp i)
  refine hs.finite_of_divisors hd (((finite_divisors hP).union hf).subset ?_) A hA
  rintro Y ⟨hY, ht⟩
  by_cases hy : ∀ i, 0 < (L i).data.p Y
  · rw [Variation.moving_rank_whole (B := B) W.V z] at ht
    exact .inl ⟨hY, hy, ht⟩
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  have he : Y ≠ E := by rintro rfl; omega
  have hd' := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Y) he)
  exact .inr (mem_iUnion.mpr ⟨i, by omega, le_antisymm hi (Int.natCast_nonneg _)⟩)

/-- Rational simplicity and period dimension at least two suffice,
without restrictions on the rank or the exceptional period fibers. -/
theorem TripleSection.simple (hs : TripleSection (B := B) W C) (hd : sdim C ≤ 1)
    {z : B.X} (hi : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy z)))
    (hp : 2 ≤ W.V.data.p E)
    (A : WeightedVariation B.M w) (hA : A.V.data.p E = 0) :
    (optima (W.plus A).V.data.e (inside (C : Set B.X))).Finite := by
  refine hs.of_large_factors hd (fun _ : Unit => W.V) (z := z) ?_ (fun _ => hp) A hA
  simpa using W.V.simple_detects hi

end
end ZilberPink.Coordinates.FrozenOne
