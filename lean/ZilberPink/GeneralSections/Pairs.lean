import ZilberPink.BKUFrozenRank
import ZilberPink.DisjointCuspTests
import ZilberPink.FrozenOneOptima
import ZilberPink.FrozenOneSquare
import ZilberPink.FrozenPowerPeriod
import ZilberPink.Geometric.Positive
import ZilberPink.Geometric.Spread
import ZilberPink.GlobalCounts.Criterion
import ZilberPink.ModelConjugation.Directions
import ZilberPink.UFFiberDimension

/-!
# A curve section with all frozen anchors
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set WeightedVariation ModelConjugation HorizontalDimension ConjugateCount
open private Variation.frozenPair_lower from ZilberPink.Geometric.Families
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
local notation "E" => whole B.X
local notation "S" => B.product B
local notation "J" => W.externalPair (A := B) (B := B) W

/-- Every pair of distinct points belongs to a joint rank locus
of codimension at most two in the square of the ambient base. -/
def PairSection (C : Subvariety B.X) : Prop :=
  ∀ u ∈ (C : Set B.X), ∀ x ∈ (C : Set B.X), u ≠ x →
    ∃ T : Subvariety (B.product B).X, Secants.pair B u x ∈ (T : Set (B.product B).X) ∧
      (J).V.data.a T = (W.V.frozenPair u).pointOrbitRank x ∧ 2 * sdim E - 2 ≤ sdim T

variable {W} {C : Subvariety B.X} {u x : B.X}

private theorem PairSection.slice (hs : PairSection (B := B) W C)
    (hu : u ∈ (C : Set B.X)) (hx : x ∈ (C : Set B.X)) (hne : u ≠ x) :
    ∃ Y : Subvariety B.X, x ∈ (Y : Set B.X) ∧ W.V.data.a Y = W.V.pointOrbitRank x ∧
      (W.V.frozenPair u).data.a Y = (W.V.frozenPair u).pointOrbitRank x ∧
      sdim E - 2 ≤ sdim Y ∧ (W.V.pointOrbitRank u < W.V.data.a E → sdim E - 1 ≤ sdim Y) := by
  obtain ⟨T, hz, hr, hd⟩ := hs u hu x hx hne
  let z := Secants.pair B u x
  let f : (B.product B).M.RegularInCharts B.M (fun x => x.fst) := B.M.regular_fst B.M
  let g : (B.product B).M.RegularInCharts B.M (fun x => x.snd) := B.M.regular_snd B.M
  let L : WeightedVariation (B.product B).M w := pullback f W
  let R : WeightedVariation (B.product B).M w := pullback g W
  have he : (L.plus R).V.data.a T = (L.plus R).V.data.a (point z) := by
    rw [Variation.domain_point]
    exact hr
  have hT : point z ≤ T := singleton_subset_iff.mpr hz
  have ha := (MovingField.left L R).increment (B.product B).smooth hT
  have hb := (MovingField.right L R).increment (B.product B).smooth hT
  rw [he] at ha hb
  have h₁ : W.V.data.a (f.imageClosure T) ≤ W.V.pointOrbitRank u := by
    have ht : L.V.data.a T ≤ L.V.data.a (point z) := by omega
    rw [Variation.domain_point] at ht
    exact (W.V.pullback_ranks f B.smooth T).2.symm.le.trans ht
  have h₂ : R.V.data.a T ≤ W.V.pointOrbitRank x := by
    have ht : R.V.data.a T ≤ R.V.data.a (point z) := by omega
    rw [Variation.domain_point] at ht
    exact ht
  letI := (B.product B).M.noetherian
  obtain ⟨Z, hZ, hZ'⟩ := exists_maximal_inside (f.closed_fiberIn T u)
    (show point z ∈ inside _ from singleton_subset_iff.mpr ⟨hz, rfl⟩)
  have hz' : z ∈ (Z : Set (B.product B).X) := hZ' rfl
  have hzt : Z ≤ T := hZ.1.trans inter_subset_left
  have hfst (y : (B.product B).X) (hy : y ∈ (Z : Set (B.product B).X)) : y.fst = u := (hZ.1 hy).2
  let Y := g.imageClosure Z
  have hx' : x ∈ (Y : Set B.X) := subset_closure ⟨z, hz', rfl⟩
  have hei : sdim Y = sdim Z := g.sdim_imageClosure_eq_of_injOn Z (fun v hv y hy h =>
    ProjectiveModel.Product.ext ((hfst v hv).trans (hfst y hy).symm) h)
  have hdim := f.fiber_dim hZ
  have hd' := (sdim_strictMono B.smooth.1).monotone (le_whole (f.imageClosure T))
  refine ⟨Y, hx', le_antisymm ?_ ((W.V.domain_isGreatest Y).2 ⟨x, hx', rfl⟩),
    le_antisymm ?_ (((W.V.frozenPair u).domain_isGreatest Y).2 ⟨x, hx', rfl⟩), by omega, fun h => ?_⟩
  · exact (W.V.pullback_ranks g B.smooth Z).2.symm.le.trans ((R.V.domain_mono hzt).trans h₂)
  · let V := W.V.frozenPair u
    rw [←(V.pullback_ranks g B.smooth Z).2]
    obtain ⟨v, hv, he'⟩ := ((V.pullback g).domain_isGreatest Z).1
    have h : (V.pullback g).pointOrbitRank v = (J).V.pointOrbitRank v := by
      change (W.V.frozenPair u).pointOrbitRank v.snd = (W.V.frozenPair v.fst).pointOrbitRank v.snd
      rw [hfst v hv]
    exact he'.symm.le.trans (h.le.trans (((J).V.domain_isGreatest T).2 ⟨v, hzt hv, rfl⟩ |>.trans_eq hr))
  have hl := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole (f.imageClosure T))
    (ne_of_apply_ne W.V.data.a (h₁.trans_lt h).ne))
  omega

variable {P : Subvariety B.X → Prop} {z : B.X}

/-- Divisors with a monodromy orbit loss of at least two, tested by
the detecting systems, have a finite list independent of the anchor. -/
private theorem finite_divisors (hP : W.V.DetectsMonodromy (B := B) z P) :
    {Y : Subvariety B.X | sdim E - 1 ≤ sdim Y ∧ P Y ∧
      W.V.restrictedMonodromyRank Y < W.V.monodromyOrbitRank z - 1}.Finite := by
  letI := B.M.noetherian
  let A := {Y : Subvariety B.X | sdim E - 1 ≤ sdim Y ∧ P Y ∧
      W.V.restrictedMonodromyRank Y < W.V.monodromyOrbitRank z - 1}
  let D := closure (ZilberPink.locus A)
  have hn : ¬ (E : Set B.X) ⊆ D := by
    intro hd
    obtain ⟨I, hI, s, L, hL⟩ := hP.1
    letI := hI
    have ht : ((E : Set B.X) ∩ univ).Nonempty := ⟨z, mem_univ _, mem_univ _⟩
    obtain ⟨Y, _, _, ha, hp, hm⟩ := weak_density W.V L (W.V.monodromyOrbitRank z - sdim E)
      isOpen_univ ht (hd.trans (closure_mono (by
        refine iUnion₂_subset fun Y h y hy => ?_
        obtain ⟨h₁, h₂, h₃⟩ := h
        exact mem_iUnion₂.mpr ⟨Y, ⟨le_whole Y, (hL Y).mp h₂, by omega⟩, hy⟩)))
    rw [hP.2 Y ha ((hL Y).mpr hp)] at hm
    have hl := (sdim_strictMono B.smooth.1).monotone (le_whole Y)
    omega
  change A.Finite
  refine (finite_maximalMembers_inside (show IsClosed D from isClosed_closure)).subset ?_
  intro Y hY
  refine ⟨fun x hx => subset_closure (mem_iUnion₂.mpr ⟨Y, hY, hx⟩), fun T hT hl => ?_⟩
  have ht := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole T) (fun he => hn (he ▸ hT)))
  have hd := sdim_strictMono B.smooth.1 hl
  have hh := hY.1
  omega

open RankSections

private theorem point_drop {r : ℕ} {V : Variation B.M r} (hd : sdim C = 1)
    (hx : x ∈ optimalPoints V C) : V.pointOrbitRank x < V.data.a C - 1 := by
  have hn : point x ≠ C := ne_of_apply_ne sdim (by rw [B.point_dim, hd]; exact zero_ne_one)
  have ht := hx.2 C Subset.rfl (lt_of_le_of_ne hx.1 hn)
  rwa [Variation.source_defect_point, Variation.source_defect_sdim, hd] at ht

end
end ZilberPink.Coordinates.FrozenOne

/-!
## Curve sections meeting the open of generic fiber dimension
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set RankSections ConjugateCount WeightedVariation

open private Variation.frozenPair_lower from ZilberPink.Geometric.Families
noncomputable section
variable {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}
    {C : Subvariety B.X} {P : Subvariety B.X → Prop} {z : B.X} {U : Set B.X}
local notation "E" => whole B.X

private theorem finite_off_open (hd : sdim C ≤ 1) (ho : IsOpen U)
    (hne : ((C : Set B.X) ∩ U).Nonempty) : ((C : Set B.X) \ U).Finite := by
  obtain ⟨x, hx, hu⟩ := hne
  exact B.M.finite_proper_curve hd (C.isClosed.sdiff ho) diff_subset (fun h => (h hx).2 hu)

variable (hs : PairSection (B := B) W C) (hd : sdim C = 1) (ho : IsOpen U)
    (hne : ((C : Set B.X) ∩ U).Nonempty) (hP : W.V.DetectsMonodromy (B := B) z P)
    (hp : ∀ Y, sdim (whole B.X) - 2 ≤ sdim Y → ((Y : Set B.X) ∩ U).Nonempty → P Y)

include hs hd ho hne hP hp

/-- Partitioning by the stationary kernel and the individual rank
allows comparison with an anchor of the same rank. Only members
meeting the open have to pass the monodromy tests. -/
theorem PairSection.stationary_open (D : WeightedVariation B.M w) (hD : D.V.data.p E = 0) :
    (optimalPoints (D.plus W).V C).Finite := by
  have he : (D.plus W).V.data.e = (W.plus D).V.data.e := by
    funext Y
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
    exact congrArg (· - sdim Y) (W.V.directSum_rank_comm D.V (D.weight.trans W.weight.symm) Y)
  unfold optimalPoints
  rw [he]
  change (optimalPoints (W.plus D).V C).Finite
  let A := {Y : Subvariety B.X | (sdim E - 1 ≤ sdim Y ∧ P Y ∧
      W.V.restrictedMonodromyRank Y < W.V.monodromyOrbitRank z - 1) ∧ ¬C ≤ Y}
  have hA : A.Finite := (finite_divisors hP).subset (fun _ h => h.1)
  let F := ((C : Set B.X) \ U) ∪ ⋃ Y ∈ A, (C : Set B.X) ∩ (Y : Set B.X)
  have hF : F.Finite := (finite_off_open hd.le ho hne).union (hA.biUnion (fun Y hY =>
    B.M.finite_proper_curve hd.le (C.isClosed.inter Y.isClosed) inter_subset_left
      (fun h => hY.2 (h.trans inter_subset_right))))
  let X := optimalPoints (W.plus D).V C
  let f := fun x => (kernel (B := B) D W z x, W.V.pointOrbitRank x)
  have hmax (x : B.X) : W.V.pointOrbitRank x ≤ W.V.data.a E := (W.V.domain_isGreatest E).2 ⟨x, mem_univ _, rfl⟩
  have hf : (range f).Finite := ((kernel_finite D W z).prod (finite_Icc 0 (W.V.data.a E))).subset (by
    rintro _ ⟨x, rfl⟩
    have hn : 0 ≤ W.V.pointOrbitRank x := by rw [←W.V.domain_point]; exact Int.natCast_nonneg _
    exact ⟨mem_range_self x, hn, hmax x⟩)
  have hi : InjOn f (X \ F) := by
    intro x hx u hu hh
    obtain ⟨hk, hr⟩ := Prod.mk.inj hh
    by_contra hn
    have hx' : x ∈ U := by by_contra h; exact hx.2 (.inl ⟨hx.1.1 rfl, h⟩)
    have hh' : x ∈ optimalPoints (W.V.frozenPair u) C := optimal D W z hD hk.symm.le rfl hx.1
    have ht := point_drop hd hh'
    obtain ⟨Y, hY, he, hy, hy₂, hy₁⟩ := PairSection.slice hs (hu.1.1 rfl) (hx.1.1 rfl) (Ne.symm hn)
    have hy' := hp Y hy₂ ⟨x, hY, hx'⟩
    have hl := Variation.frozenPair_lower W.V u Y
    have hb := (W.V.frozenPair u).domain_mono (le_whole C)
    rw [W.V.frozenPair_moving_rank (B := B) u, W.V.monodromyOrbitRank_constant u z] at hb
    have hm : W.V.restrictedMonodromyRank Y < W.V.monodromyOrbitRank z - 1 := by omega
    have ha : W.V.pointOrbitRank u < W.V.data.a E := lt_of_le_of_ne (hmax u) (fun h => by
      have := hP.2 Y (he.trans (hr.trans h)) hy'; omega)
    have hcy : ¬C ≤ Y := fun h => by have := (W.V.frozenPair u).domain_mono h; omega
    exact hx.2 (.inr (mem_iUnion₂.mpr ⟨Y, ⟨⟨hy₁ ha, hy', hm⟩, hcy⟩, hx.1.1 rfl, hY⟩))
  have hh : (X \ F).Finite := (hf.subset (image_subset_range _ _)).of_finite_image hi
  exact (hh.union hF).subset (fun x hx => by by_cases h : x ∈ F; exact .inr h; exact .inl ⟨hx, h⟩)

theorem PairSection.estimates_open (D : WeightedVariation B.M w) (hD : D.V.data.p E = 0) :
    let V := (D.plus W).V
    (optima V.data.e (inside (C : Set B.X))).Finite ∧ ConjugateDrop V C ∧ DegreeEstimate V C := by
  intro V
  have h : (optimalPoints V C).Finite := hs.stationary_open hd ho hne hP hp D hD
  obtain ⟨F, hF⟩ := B.parameters_closed h.isClosed
  obtain ⟨N, hN⟩ := (h.image fun x => RationalAdvance.lieDenominator V (point x)).bddAbove
  refine ⟨?_, ⟨F, fun σ hσ s ht x hx _ => ?_⟩, fun _ => ⟨N, 0, fun x hx _ _ _ => ?_⟩⟩
  · refine ((h.image (fun x => point x)).insert C).subset fun Y hY => ?_
    rcases (show Y ≤ C from hY.1).eq_or_lt with he|hl
    · exact .inl he
    obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
    have he : point x = Y := by
      by_contra hn
      have := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (show point x ≤ Y from singleton_subset_iff.mpr hx) hn)
      have := sdim_strictMono B.smooth.1 hl
      have := B.point_dim x
      omega
    exact .inr ⟨x, show point x ∈ _ from he.symm ▸ hY, he⟩
  · have hy : s x ∈ optimalPoints V C := (hF σ hσ s ht).le (mem_image_of_mem _ hx)
    rw [Variation.source_defect_point, Variation.source_defect_sdim, hd]
    exact point_drop hd hy
  simpa only [pow_zero, mul_one] using hN (mem_image_of_mem _ hx)

end
end ZilberPink.Coordinates.FrozenOne

/-!
## Curve sections meeting the open of generic fiber dimension
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set RankSections ConjugateCount WeightedVariation

open private Variation.frozenPair_lower from ZilberPink.Geometric.Families

noncomputable section
variable {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}
    {C : Subvariety B.X} {P : Subvariety B.X → Prop} {z : B.X} {U : Set B.X}
local notation "E" => whole B.X

variable (hs : PairSection (B := B) W C) (hd : sdim C = 1) (ho : IsOpen U)
    (hne : ((C : Set B.X) ∩ U).Nonempty) (hP : W.V.DetectsMonodromy (B := B) z P)
    (hp : ∀ Y, sdim (whole B.X) - 2 ≤ sdim Y → ((Y : Set B.X) ∩ U).Nonempty → P Y)

include hs hd ho hne hP hp

/-- One finite exceptional set works for every anchor in the curve.
The anchor itself can be a drop even away from that set. -/
theorem PairSection.uniform_open :
    ∃ F : Set B.X, F.Finite ∧ ∀ u ∈ (C : Set B.X), ∀ x ∈ (C : Set B.X),
      (W.V.frozenPair u).pointOrbitRank x < (W.V.frozenPair u).data.a C - 1 → x ∈ insert u F := by
  let A := {Y : Subvariety B.X | (sdim E - 1 ≤ sdim Y ∧ P Y ∧
      W.V.restrictedMonodromyRank Y < W.V.monodromyOrbitRank z - 1) ∧ ¬C ≤ Y}
  have hA : A.Finite := (finite_divisors hP).subset (fun _ h => h.1)
  let D := ⋃ Y ∈ A, (C : Set B.X) ∩ (Y : Set B.X)
  have hD : D.Finite := hA.biUnion (fun Y hY => B.M.finite_proper_curve hd.le
    (C.isClosed.inter Y.isClosed) inter_subset_left (fun h => hY.2 (h.trans inter_subset_right)))
  let L := {x ∈ (C : Set B.X) | W.V.pointOrbitRank x < W.V.data.a E}
  let T := {x ∈ L | ∀ y ∈ L, y = x}
  have hT : T.Subsingleton := fun _ h₁ _ h₂ => h₂.2 _ h₁.1
  let G := (C : Set B.X) \ U
  let X := fun u => Legendre.DisjointCusp.below (W.V.frozenPair u) C
  have hX (u : B.X) : (X u).Finite := (Legendre.DisjointCusp.curve_iff _ C hd.le).mp
    (hs.estimates_open hd ho hne hP hp (W.freeze u) (ShortPower.period_freeze (A := B) W u E)).1
  have hG : G.Finite := finite_off_open hd.le ho hne
  refine ⟨(G ∪ ⋃ u ∈ G, X u) ∪ (T ∪ D),
    (hG.union (hG.biUnion (fun u _ => hX u))).union (hT.finite.union hD), fun u hu x hx ht => ?_⟩
  by_cases he : u = x
  · exact .inl he.symm
  right
  by_cases hx' : x ∈ U
  swap; · exact .inl (.inl ⟨hx, hx'⟩)
  by_cases hu' : u ∈ U
  swap
  · have hh : x ∈ X u := ⟨hx, by rwa [Variation.source_defect_sdim, hd]⟩
    exact .inl (.inr (mem_iUnion₂.mpr ⟨u, ⟨hu, hu'⟩, hh⟩))
  right
  have hr := (W.V.frozenPair u).domain_mono (le_whole C)
  rw [W.V.frozenPair_moving_rank (B := B) u, W.V.monodromyOrbitRank_constant u z] at hr
  have ha : W.V.pointOrbitRank u ≤ W.V.data.a E := (W.V.domain_isGreatest E).2 ⟨u, mem_univ u, rfl⟩
  rcases ha.lt_or_eq with ha|ha
  · obtain ⟨Y, hY, _, hy, hy₂, hy₁⟩ := PairSection.slice hs hu hx he
    have hl := Variation.frozenPair_lower W.V u Y
    have hm : W.V.restrictedMonodromyRank Y < W.V.monodromyOrbitRank z - 1 := by omega
    have hn : ¬C ≤ Y := fun h => by have := (W.V.frozenPair u).domain_mono h; omega
    exact .inr (mem_iUnion₂.mpr ⟨Y, ⟨⟨hy₁ ha, hp Y hy₂ ⟨x, hY, hx'⟩, hm⟩, hn⟩, hx, hY⟩)
  obtain ⟨Y, hyu, hY, hy, hy₂, _⟩ := PairSection.slice hs hx hu (Ne.symm he)
  have hm := hP.2 Y (hY.trans ha) (hp Y hy₂ ⟨u, hyu, hu'⟩)
  have hl := Variation.frozenPair_lower W.V x Y
  rw [hm, hy, W.V.frozenPair_rank_swap] at hl
  have hlo : W.V.pointOrbitRank x < W.V.data.a E - 1 := by omega
  by_cases h : ∀ y ∈ L, y = x
  · exact .inl ⟨⟨hx, by omega⟩, h⟩
  push Not at h
  obtain ⟨v, ⟨hv, hv'⟩, hne⟩ := h
  obtain ⟨Z, hZ, hz, _, hz₂, hz₁⟩ := PairSection.slice hs hv hx hne
  have hz' := W.V.orbit_loss_le_monodromy_loss Z z
  have hh : W.V.restrictedMonodromyRank Z < W.V.monodromyOrbitRank z - 1 := by omega
  have hn : ¬C ≤ Z := fun h => by
    have : W.V.pointOrbitRank u ≤ W.V.data.a Z := (W.V.domain_isGreatest Z).2 ⟨u, h hu, rfl⟩
    omega
  exact .inr (mem_iUnion₂.mpr ⟨Z, ⟨⟨hz₁ hv', hp Z hz₂ ⟨x, hZ, hx'⟩, hh⟩, hn⟩, hx, hZ⟩)

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Coordinates.FrozenOne

open Set
noncomputable section
variable {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}
    {C : Subvariety B.X} {P : Subvariety B.X → Prop} {z : B.X} {U : Set B.X}
local notation "E" => whole B.X

/-- The anchors may all be taken in the input. The finite choice
of anchors is allowed to depend on the stationary summand. -/
theorem finite_of_frozen_fibers (A : WeightedVariation B.M w) (hA : A.V.data.p E = 0)
    (h : ∀ u ∈ (C : Set B.X), (optima (W.V.frozenPair u).data.e (inside (C : Set B.X))).Finite) :
    (optima (W.plus A).V.data.e (inside (C : Set B.X))).Finite := by
  obtain ⟨F, hFC, hfin, hf⟩ := exists_finite_samples W A hA (C : Set B.X)
  refine (hfin.biUnion (fun u hu => h u (hFC hu))).subset fun Y hY => ?_
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  obtain ⟨u, hu, ho⟩ := hf _ Y hY ⟨x, hx, hY.1 hx⟩
  exact mem_iUnion₂.mpr ⟨u, hu, ho⟩

theorem PairSection.finite_on_open (hs : PairSection (B := B) W C) (hd : sdim C = 1) (ho : IsOpen U)
    (hne : ((C : Set B.X) ∩ U).Nonempty) (hP : W.V.DetectsMonodromy (B := B) z P)
    (hp : ∀ Y, sdim E - 2 ≤ sdim Y → ((Y : Set B.X) ∩ U).Nonempty → P Y)
    (A : WeightedVariation B.M w) (hA : A.V.data.p E = 0) :
    (optima (W.plus A).V.data.e (inside (C : Set B.X))).Finite := by
  obtain ⟨F, hF, he⟩ := hs.uniform_open hd ho hne hP hp
  apply finite_of_frozen_fibers A hA
  intro u hu
  apply (Legendre.DisjointCusp.curve_iff _ C hd.le).mpr
  refine (hF.insert u).subset ?_
  rintro x ⟨hx, ht⟩
  rw [Variation.source_defect_sdim, hd] at ht
  exact he u hu x hx ht

end
end ZilberPink.Coordinates.FrozenOne
