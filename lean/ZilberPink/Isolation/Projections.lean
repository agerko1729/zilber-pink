import ZilberPink.Isolation.Selection
import ZilberPink.Isolation.Atypical
import ZilberPink.Slicing.Count

/-!
# Period bounds for projections of maximal atypical members
-/

/-!
## Period dimensions of projections at a maximal excessive loss
-/

namespace ZilberPink.Coordinates
open Set RankSections
noncomputable section
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {U : Variation B.M s}
    {Y W : Subvariety B.X}

namespace Variation.LocalHodgeRepresentation

/-- On projecting a maximal source-defect drop to a represented
system, either it remains maximal or neither defect drops anywhere
between it and the input. In the first case the period dimension
of the projection falls by at least the source codimension. -/
theorem maximal_projection (h : V.LocalHodgeRepresentation U)
    (hw : W ∈ maximalMembers (excessive V Y)) :
    (W ∈ maximalMembers (excessive U Y) ∧ sdim Y - sdim W ≤ U.data.p Y - U.data.p W) ∨
    (∀ Z, W ≤ Z → Z ≤ Y → U.data.e Y ≤ U.data.e Z ∧ U.data.δ Y ≤ U.data.δ Z) := by
  have unique (Z : Subvariety B.X) (hl : W ≤ Z) (hz : Z ≤ Y)
      (he : U.data.e Z < U.data.e Y) : W = Z := by
    have hi := h.increment B.smooth hz
    have hd : V.data.e Z < V.data.e Y := by
      simp only [source_defect_sdim] at he ⊢
      omega
    exact eq_of_le_of_not_lt hl (hw.2 Z ⟨hz, hd⟩)
  by_cases he : U.data.e W < U.data.e Y
  · left
    have hm : W ∈ maximalMembers (excessive U Y) :=
      ⟨⟨hw.1.1, he⟩, fun Z hz hl => hl.ne (unique Z hl.le hz.1 hz.2)⟩
    obtain ⟨T, ht, hy, ha, hp⟩ := U.exists_same_orbit_extension (B := B) hw.1.1
    have hd := (sdim_strictMono B.smooth.1).monotone ht
    have hex : U.data.e T < U.data.e Y := by
      simp only [source_defect_sdim] at he ⊢
      omega
    rw [← unique T ht hy hex] at hp
    exact ⟨hm, by omega⟩
  right
  have source (Z : Subvariety B.X) (hl : W ≤ Z) (hz : Z ≤ Y) : U.data.e Y ≤ U.data.e Z :=
    le_of_not_gt fun hg => he ((unique Z hl hz hg).symm ▸ hg)
  intro Z hl hz
  obtain ⟨T, ht, hy, ha, hp⟩ := U.exists_same_orbit_extension (B := B) hz
  have hd := source T (hl.trans ht) hy
  have hr := U.period_mono ht
  simp only [source_defect_sdim] at hd
  exact ⟨source Z hl hz, by unfold Data.δ; omega⟩

end Variation.LocalHodgeRepresentation

namespace OrbitLoss

open Classical WeightedVariation PairLoss
variable {H K : Finset (WeightedVariation B.M 0)} {x : B.X}

/-- At a minimal isolated loss, the loss on every proper projection
is bounded by that projection's own period dimension. Its generic
period defect must also be strictly smaller than that of the list. -/
theorem isolated_projection (hx : x ∈ isolatedLow (B := B) H Y) (hk : K ⊂ H) :
    score (point x) Y K ≤ (sum K.toList).V.data.p Y ∧
      (sum K.toList).V.data.δ Y < (sum H.toList).V.data.δ Y := by
  let V := (sum H.toList).V
  let U := (sum K.toList).V
  have h : V.LocalHodgeRepresentation U := representation_sum _ fun _ ht =>
    (quotient_of_mem (Finset.mem_toList.mpr (hk.1 (Finset.mem_toList.mp ht)))).representation
  have hl : point x ≤ Y := singleton_subset_iff.mpr hx.1.1
  have hm : point x ∈ maximalMembers (excessive V Y) :=
    ⟨⟨hl, hx.1.2.1⟩, fun Z hz ht => ht.ne' (hx.1.2.2 Z hz.1 (ht.le rfl) hz.2)⟩
  have low : U.data.a Y - U.data.a (point x) ≤ sdim Y := hx.2 K hk
  rcases h.maximal_projection hm with ⟨hh, _⟩ | hv
  · have hd := hh.1.2
    simp only [Variation.source_defect_sdim, B.point_dim] at hd
    omega
  have hd := (hv _ le_rfl hl).2
  have he := hm.1.2
  have hr := h.orbit_le (point x)
  have hp := V.period_le_sdim Y
  simp only [Variation.source_defect_sdim, B.point_dim] at he
  change U.data.a Y - U.data.a (point x) ≤ U.data.p Y ∧ U.data.δ Y < V.data.δ Y
  simp only [Data.δ, Variation.period_point] at hd ⊢
  omega

end OrbitLoss

end
end ZilberPink.Coordinates

/-!
## Period dimensions of higher-level factors

A loss arising from the higher-level part extends to a special
subvariety of small codimension and smaller source defect. Joint
period dimensions enter the bound only for pairs whose individual
orbit dimensions and adjoint levels agree.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set Classical WeightedVariation PairLoss
noncomputable section
variable {B : ModelObj} {w : ℤ} {z : B.X}
local notation "W" => WeightedVariation B.M w
local notation "S" => whole B.X

open HodgeSum in
theorem period_plus_le (U V : W) (Y : Subvariety B.X) :
    (U.plus V).V.data.p Y ≤ U.V.data.p Y + V.V.data.p Y := by
  let J := (U.plus V).V
  obtain ⟨d, ⟨i, f, D, hf, hg, hD, hk⟩, he⟩ : ∃ d, J.periodTest (Y : Set B.X) d ∧ (d:ℤ) = J.data.p Y :=
    ⟨_, Nat.findGreatest_spec (Nat.zero_le _) (J.periodTest_zero Y.isIrreducible.1), rfl⟩
  obtain ⟨A, hA⟩ := U.V.transversality i _ _ hf (hg.mono fun _ h => h.1.1)
  obtain ⟨C, hC⟩ := V.V.transversality i _ _ hf (hg.mono fun _ h => h.1.2)
  have hh : HorizontalFrame J.label (J.H i ∘ f) (fun t => block (A t) (C t)) := hA.block hC
  have hi : flagKernel J.label (fun t => block (A t) (C t)) ⊆ {0} := by
    rw [hh.flagKernel_eq hD]
    exact hk
  have hd := dim_le_flagRanks U.V.label V.V.label A C hA.flags.self_of_nhds.1 hC.flags.self_of_nhds.1 hi
  have ha := U.V.flagRank_le_period (Z := Y) hf (hg.mono fun _ h => h.2) hg.self_of_nhds.1.1 hA
  have hc := V.V.flagRank_le_period (Z := Y) hf (hg.mono fun _ h => h.2) hg.self_of_nhds.1.2 hC
  change J.data.p Y ≤ _
  omega

/-- One bound for individual periods and for pairs of equal orbit
dimension and adjoint level. A level-two summand is allowed if
its period dimension is at most one. -/
structure ProfileBound (z : B.X) (H : Finset W) (k d : ℤ) : Prop where
  one_le : 1 ≤ k
  higher : ∀ U ∈ H, Higher (B := B) z U k
  single : ∀ U ∈ H, U.V.data.p S ≤ d
  levelTwo : ∀ U ∈ H, LevelAtMostTwo (B := B) U.V → U.V.data.p S ≤ 1
  pair : ∀ U ∈ H, ∀ V ∈ H, U ≠ V → U.V.data.a S = V.V.data.a S →
    (∀ j, LevelAtMost (B := B) U.V j ↔ LevelAtMost (B := B) V.V j) → (U.plus V).V.data.p S ≤ d

variable {H L : Finset (WeightedVariation B.M w)} {k d : ℤ} {U V : WeightedVariation B.M w} {Z : Subvariety B.X}

/-- Twice a bound for the individual period dimensions always works
above level two. -/
theorem ProfileBound.of_single (hh : ∀ U ∈ H, Higher (B := B) z U 2)
    (hp : ∀ U ∈ H, U.V.data.p S ≤ d) : ProfileBound (B := B) z H 2 (2*d) where
  one_le := by norm_num
  higher := hh
  single U hu := by
    have h := hp U hu
    have hn : 0 ≤ U.V.data.p S := Int.natCast_nonneg _
    omega
  levelTwo U hu ht := ((hh U hu).higher ht).elim
  pair U hu V hv _ _ _ := by
    have h := period_plus_le U V S
    have h₁ := hp U hu
    have h₂ := hp V hv
    omega

private theorem ProfileBound.above_one (h : ProfileBound (B := B) z H k d) (hu : U ∈ H) :
    Higher (B := B) z U 1 :=
  ⟨(h.higher U hu).full, (h.higher U hu).simple, fun hh => (h.higher U hu).higher
    (fun y A ha i j hij => hh y A ha i j (h.one_le.trans_lt hij))⟩

private theorem ProfileBound.single_drop (h : ProfileBound (B := B) z H k d) (hu : U ∈ H)
    (hd : U.V.data.a Z < U.V.data.a S) :
    ∃ T ∈ U.V.data.special, Z ≤ T ∧ U.V.data.a T = U.V.data.a Z ∧ U.V.data.e T < U.V.data.e S := by
  have hh := h.above_one hu
  by_cases h₂ : LevelAtMostTwo (B := B) U.V
  swap
  · exact drop_of_level U.V (monodromyAbove_of_simple U.V hh.full hh.simple h₂) hd
  obtain ⟨T, ht, hzt, he⟩ := U.V.exists_special_above B.smooth.1 Z
  have hr := U.V.domain_eq_smooth B.smooth hzt he.symm
  have hm := (U.V.inequalities_of_closed B.smooth (U.V.closedTransported B.smooth) ht (le_whole T)).1
  have hn : 0 ≤ U.V.data.p T := Int.natCast_nonneg _
  have hp := h.levelTwo U hu h₂
  have hs := ne_one_of_level U.V hh.monodromy_above Z
  refine ⟨T, ht, hzt, hr.symm, ?_⟩
  simp only [Variation.source_defect_sdim]
  omega

private theorem ordinary_contribution {x : B.X}
    (hh : Higher (B := B) z U k) (hu : score (point x) S {U} = 0)
    (hv : score (point x) S {V} = 0) (hp : 0 < score (point x) S {U, V}) :
    score (point x) S {U, V} = U.V.data.a S ∧
      ∀ j, LevelAtMost (B := B) V.V j → LevelAtMost (B := B) U.V j := by
  have h := le_whole (point x)
  have h₀ : score (point x) S (∅ : Finset W) = 0 :=
    le_antisymm ((score_mono h (Finset.empty_subset _)).trans_eq hu)
      (sub_nonneg.mpr ((sum _).V.domain_mono h))
  have he : score (point x) S {U, V} - score (point x) S {V} = U.V.data.a S :=
    simple_jump U V ∅ hh.full hh.simple (hu.trans h₀.symm) (hv.symm ▸ hp)
  refine ⟨by omega, fun j hj => ?_⟩
  by_contra! hn
  rw [score_singleton h, loss, Variation.domain_point] at hu
  exact hp.ne' ((mixed_pair_of_level (x := x) U V hh.full hh.simple hn hj (by omega)).trans hv)

variable {r : ℕ} {A : Variation B.M r} {C : WeightedVariation B.M w}

private theorem lift_drop {s : ℕ} (T : Variation B.M s)
    (hi : ∀ Y, T.data.a S - T.data.a Y ≤ A.data.a S - A.data.a Y)
    (hp : T.data.p S ≤ d)
    (hs : ∃ Y ∈ T.data.special, Z ≤ Y ∧ T.data.a Y = T.data.a Z ∧ T.data.e Y < T.data.e S) :
    ∃ Y ∈ A.data.special, Z ≤ Y ∧ sdim S - sdim Y ≤ d ∧ A.data.e Y < A.data.e S := by
  obtain ⟨Y, hy, hzy, _, ht⟩ := hs
  have hc := (T.inequalities_of_closed B.smooth (T.closedTransported B.smooth) hy (le_whole Y)).1
  have hn : 0 ≤ T.data.p Y := Int.natCast_nonneg _
  have hj := hi Y
  obtain ⟨D, hd, hle, hg⟩ := A.exists_special_above B.smooth.1 Y
  have hm := (sdim_strictMono B.smooth.1).monotone hle
  have he := A.domain_eq_smooth B.smooth hle hg.symm
  refine ⟨D, hd, hzy.trans hle, by omega, ?_⟩
  simp only [Variation.source_defect_sdim] at ht ⊢
  omega

section
variable (h : ProfileBound (B := B) z H k d)
    (hl : ∀ U ∈ L, LevelAtMost (B := B) U.V k) (hc : C.V.data.p (whole B.X) = 0)
    (ha : ∀ Y, A.data.a Y = (sum (H ∪ L ∪ {C}).toList).V.data.a Y)
include h hl hc ha

/-- Either the lower-level and stationary slots account for the entire
loss, or a special of codimension at most the bound and smaller source
defect contains the input. No period-fiber bound is required. -/
theorem ProfileBound.loss_or_excess (Z : Subvariety B.X) :
    A.data.a S - A.data.a Z = score Z S (L ∪ {C}) ∨
      ∃ Y ∈ A.data.special, Z ≤ Y ∧ sdim S - sdim Y ≤ d ∧ A.data.e Y < A.data.e S := by
  let R := H ∪ L ∪ {C}
  have hr : H ∪ {C} ⊆ R := Finset.union_subset_union Finset.subset_union_left (fun _ t => t)
  have hr' : L ∪ {C} ⊆ R := Finset.union_subset_union Finset.subset_union_right (fun _ t => t)
  have equal (Y : Subvariety B.X) : A.data.a S - A.data.a Y = score Y S R :=
    congrArg₂ (· - ·) (ha S) (ha Y)
  have mono {K : Finset W} (hk : K ⊆ R) (Y : Subvariety B.X) :
      score Y S K ≤ A.data.a S - A.data.a Y := (score_mono (le_whole Y) hk).trans_eq (equal Y).symm
  obtain ⟨x, hx, he⟩ := ((sum R.toList).V.domain_isGreatest Z).1
  have hp : point x ≤ Z := singleton_subset_iff.mpr hx
  have at_x {K : Finset W} (hk : K ⊆ R) : score (point x) S K = score Z S K := by
    have hm := score_mono hp hk
    have hn := (sum K.toList).V.domain_mono hp
    rw [← Variation.domain_point] at he
    simp only [score, loss] at hm ⊢
    omega
  by_cases hzero : score (point x) S (H ∪ {C}) = 0
  · left
    rw [equal, ←at_x (K := R) (fun _ t => t), ←at_x hr']
    exact loss_eq_low x H L {C} h.higher hl hzero
  right
  by_cases hs : ∃ U ∈ H, U.V.data.a Z < U.V.data.a S
  · obtain ⟨U, hu, hd⟩ := hs
    refine lift_drop U.V (fun Y => ?_) (h.single U hu) (h.single_drop hu hd)
    have hv := mono (Finset.singleton_subset_iff.mpr (hr (Finset.mem_union_left _ hu))) Y
    rwa [score_singleton (le_whole Y)] at hv
  have hold (U : W) (hu : U ∈ H ∪ {C}) : score (point x) S {U} = 0 := by
    rcases Finset.mem_union.mp hu with hu' | hu'
    · rw [at_x (Finset.singleton_subset_iff.mpr (hr hu)), score_singleton (le_whole Z), loss]
      exact sub_eq_zero.mpr (le_antisymm (le_of_not_gt fun ht => hs ⟨U, hu', ht⟩)
        (U.V.domain_mono (le_whole Z)))
    rw [Finset.mem_singleton.mp hu']
    exact stationary x C hc
  have hpos : (sum (H ∪ {C}).toList).V.data.a (point x) < (sum (H ∪ {C}).toList).V.data.a S :=
    lt_of_le_of_ne ((sum _).V.domain_mono (le_whole _)) (fun he => hzero (sub_eq_zero.mpr he.symm))
  obtain ⟨U, hu, V, hv, hd⟩ := (PairDrop.lt_iff (B := B) _ (le_whole _)).mp hpos
  rw [Finset.mem_toList] at hu hv
  have hd' : 0 < score (point x) S {U, V} := by rw [score_pair (le_whole _)]; exact sub_pos.mpr hd
  have pair (U V : W) (hu : U ∈ H) (hv : V ∈ H ∪ {C}) (ht : 0 < score (point x) S {U, V}) :
      ∃ Y ∈ A.data.special, Z ≤ Y ∧ sdim S - sdim Y ≤ d ∧ A.data.e Y < A.data.e S := by
    have hu' : U ∈ H ∪ {C} := Finset.mem_union_left _ hu
    have hh := h.above_one hu
    have hsU := hold U hu'
    have hsV := hold V hv
    have hK : {U, V} ⊆ R := Finset.insert_subset (hr hu') (Finset.singleton_subset_iff.mpr (hr hv))
    have hper : (U.plus V).V.data.p S ≤ d := by
      rcases Finset.mem_union.mp hv with hv' | hv'
      · have hne : U ≠ V := by
          intro he
          rw [he, Finset.pair_eq_singleton, hsV] at ht
          exact lt_irrefl _ ht
        obtain ⟨he, hi⟩ := ordinary_contribution hh hsU hsV ht
        rw [Finset.pair_comm] at ht he
        obtain ⟨he', hi'⟩ := ordinary_contribution (h.above_one hv') hsV hsU ht
        exact h.pair U hu V hv' hne (he.symm.trans he') (fun j => ⟨hi' j, hi j⟩)
      rw [Finset.mem_singleton.mp hv', ShortPower.period_plus_fixed U C hc]
      exact h.single U hu
    rw [at_x (Finset.singleton_subset_iff.mpr (hr hu')), score_singleton (le_whole Z), loss] at hsU
    rw [at_x (Finset.singleton_subset_iff.mpr (hr hv)), score_singleton (le_whole Z)] at hsV
    rw [at_x hK, score_pair (le_whole Z)] at ht
    refine lift_drop (U.plus V).V (fun Y => ?_) hper
      (relative_drop U V hh.full hh.simple hh.higher (by omega) (hsV.symm ▸ ht))
    have hj := mono hK Y
    rwa [score_pair (le_whole Y)] at hj
  rcases Finset.mem_union.mp hu with hu' | hu'
  · exact pair U V hu' hv hd'
  rcases Finset.mem_union.mp hv with hv' | hv'
  · rw [Finset.pair_comm] at hd'
    exact pair V U hv' hu hd'
  rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv', Finset.pair_eq_singleton, stationary x C hc] at hd'
  exact (lt_irrefl _ hd').elim

end

/-- In period dimension at least two there are only finitely many
irreducible divisors of period dimension zero. -/
theorem finite_contracted_divisors (A : Variation B.M r) (hp : 2 ≤ A.data.p S) :
    {Z : Subvariety B.X | sdim Z + 1 = sdim S ∧ A.data.p Z = 0}.Finite := by
  letI := B.M.noetherian
  obtain ⟨U, ho, ⟨x, hx⟩, hb⟩ := A.exists_open_fiber_bound B.smooth
  refine (finite_maximalMembers_inside ho.isClosed_compl).subset ?_
  rintro Z ⟨hd, hz⟩
  refine ⟨fun t ht hu => ?_, fun T ht hlt => ?_⟩
  · have hf := hb Z ⟨t, ht, hu⟩
    omega
  have hT : T < S := lt_of_le_of_ne (le_whole T) (fun he => ht (he.symm ▸ mem_univ x) hx)
  have hi := sdim_strictMono B.smooth.1 hlt
  have hj := sdim_strictMono B.smooth.1 hT
  omega

variable (hc : C.V.data.p (whole B.X) = 0)
    (ha : ∀ Y, A.data.a Y = (sum (H ∪ {C}).toList).V.data.a Y)
include hc ha

/-- With no lower-level moving slots, every maximal proper special
has smaller source defect and bounded codimension. -/
theorem ProfileBound.maximal_proper (h : ProfileBound (B := B) z H k d)
    (hz : Z ∈ maximalMembers (properSpecial (B := B) A)) :
    sdim S - sdim Z ≤ d ∧ A.data.e Z < A.data.e S := by
  rcases h.loss_or_excess (A := A) (L := ∅) (by simp) hc (by rw [Finset.union_empty]; exact ha) Z with he|⟨T, ht, hzt, hd, hl⟩
  · rw [Finset.empty_union, score_singleton (le_whole _), loss] at he
    have hr := C.V.domain_eq_smooth B.smooth (le_whole Z)
      (C.V.group_eq_of_period_zero_smooth B.smooth hc (le_whole Z))
    have ha' := A.domain_lt_of_special_smooth B.smooth hz.1.1 hz.1.2
    omega
  have hT : T ∈ properSpecial (B := B) A :=
    ⟨ht, lt_of_le_of_ne (le_whole _) (ne_of_apply_ne _ hl.ne)⟩
  have he := hzt.eq_or_lt.resolve_right (hz.2 T hT)
  rw [he]
  exact ⟨hd, hl⟩

theorem ProfileBound.maximal_divisor (h : ProfileBound (B := B) z H k 1) :
    maximalMembers (properSpecial (B := B) A) ⊆ Slicing.lossTwo (B := B) A := by
  intro Z hz
  obtain ⟨hd, he⟩ := h.maximal_proper hc ha hz
  have hi := sdim_strictMono B.smooth.1 hz.1.2
  simp only [Variation.source_defect_sdim] at he
  exact ⟨show sdim Z + 1 = sdim S by omega, by omega⟩

theorem ProfileBound.finite_flat_proper (h : ProfileBound (B := B) z H k 1) (hp : 2 ≤ A.data.p S) :
    {Z ∈ maximalMembers (properSpecial (B := B) A) | A.data.p Z = 0}.Finite :=
  (finite_contracted_divisors A hp).subset fun _ hz => ⟨(h.maximal_divisor hc ha hz.1).1, hz.2⟩

/-- A global count for the entire maximal proper special family. -/
theorem ProfileBound.count_maximal (h : ProfileBound (B := B) z H k 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      let D := {Z ∈ maximalMembers (properSpecial (B := B) A) | (A.intrinsicHeight Z : ℝ) ≤ t}
      D.Finite ∧ (D.ncard : ℝ) ≤ c * t ^ ε := by
  obtain ⟨c, hc', hb⟩ := Slicing.count_intrinsic (B := B) A ε hε
  refine ⟨c, hc', fun t ht => ?_⟩
  intro D
  obtain ⟨hf, he⟩ := hb t ht
  have hs : D ⊆ {Z ∈ Slicing.lossTwo (B := B) A | (A.intrinsicHeight Z : ℝ) ≤ t} :=
    fun _ hz => ⟨h.maximal_divisor hc ha hz.1, hz.2⟩
  exact ⟨hf.subset hs, (Nat.cast_le.mpr (ncard_le_ncard hs hf)).trans he⟩

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Atypical members of expected fiber dimension

For a special subvariety whose source and period codimensions agree,
these codimensions agree on every larger special subvariety. A
maximal atypical member of this kind cannot be properly contained
in a subvariety of smaller source defect.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set Classical WeightedVariation PairLoss
noncomputable section

variable {B : ModelObj} {r : ℕ} {A : Variation B.M r} {Z T : Subvariety B.X}
local notation "S" => whole B.X

theorem equal_codimension_above (hz : Z ∈ A.data.special)
    (he : sdim S - sdim Z = A.data.p S - A.data.p Z)
    (hzt : Z ≤ T) (ht : T ∈ A.data.special) :
    sdim S - sdim T = A.data.p S - A.data.p T := by
  have hp := (A.inequalities_of_closed B.smooth (A.closedTransported B.smooth) hz hzt).1
  have hq := (A.inequalities_of_closed B.smooth (A.closedTransported B.smooth) ht (le_whole T)).1
  omega

theorem no_larger_excess (hz : Z ∈ A.data.special)
    (he : sdim S - sdim Z = A.data.p S - A.data.p Z)
    (hm : ∀ Y ∈ A.data.numerical, ¬ Z < Y) (hzt : Z < T) :
    A.data.e S ≤ A.data.e T := by
  obtain ⟨Y, hy, hty, hg⟩ := A.exists_special_above B.smooth.1 T
  have hd := equal_codimension_above hz he (hzt.le.trans hty) hy
  have hδ : A.data.δ S ≤ A.data.δ Y := le_of_not_gt fun h => hm Y ⟨hy, h⟩ (hzt.trans_le hty)
  have hr := A.domain_eq_smooth B.smooth hty hg.symm
  have hi := (sdim_strictMono B.smooth.1).monotone hty
  simp only [Variation.source_defect_sdim]
  unfold Data.δ at hδ
  omega

variable {w : ℤ} {z : B.X} {k d : ℤ} {H L : Finset (WeightedVariation B.M w)}
    {C : WeightedVariation B.M w} (h : ProfileBound (B := B) z H k d)
    (hl : ∀ U ∈ L, LevelAtMost (B := B) U.V k) (hc : C.V.data.p (whole B.X) = 0)
    (ha : ∀ Y, A.data.a Y = (sum (H ∪ L ∪ {C}).toList).V.data.a Y)
local notation "U" => WeightedVariation.V (sum (Finset.toList (L ∪ singleton C)))
include h hl hc ha

/-- Above the profile bound, a maximal drop at expected fiber dimension
inherits specialness and every orbit increment from the remaining system. -/
theorem ProfileBound.inherit (hz : Z ∈ A.data.special)
    (he : sdim S - sdim Z = A.data.p S - A.data.p Z)
    (hm : ∀ Y ∈ A.data.numerical, ¬ Z < Y) (hd : d < sdim S - sdim Z) :
    Z ∈ (U).data.special ∧ ∀ Y, Z ≤ Y → A.data.a Y - A.data.a Z = (U).data.a Y - (U).data.a Z := by
  rcases h.loss_or_excess hl hc ha Z with h₀|⟨Y, _, hzy, hb, hy⟩
  swap
  · have hlt : Z < Y := lt_of_le_of_ne hzy (fun ht => hd.not_ge (ht.symm ▸ hb))
    exact (hy.not_ge (no_larger_excess hz he hm hlt)).elim
  have hsub : L ∪ {C} ⊆ H ∪ L ∪ {C} :=
    Finset.union_subset_union Finset.subset_union_right (fun _ hi => hi)
  have eqn (Y : Subvariety B.X) (hzy : Z ≤ Y) :
      A.data.a Y - A.data.a Z = (U).data.a Y - (U).data.a Z := by
    have hp := score_mono hzy hsub
    have hq := score_mono (le_whole Y) hsub
    simp only [score, loss, ←ha] at hp hq h₀
    omega
  refine ⟨?_, eqn⟩
  intro Y hy hg
  have hs := (U).domain_eq_smooth B.smooth hy.le hg.symm
  have ht := eqn Y hy.le
  have hr := A.domain_lt_of_special_smooth B.smooth hz hy
  omega

/-- Transferring maximality uses the same singular preimage as the
original system. For numerical members the conclusion includes
maximality among all subvarieties of smaller source defect. -/
theorem ProfileBound.inherit_optima {D : Set (Subvariety B.X)}
    (hz : Z ∈ maximalMembers (A.data.atypical D))
    (he : sdim S - sdim Z = A.data.p S - A.data.p Z) (hd : d < sdim S - sdim Z) :
    Z ∈ (U).data.special ∧ (Z ∈ A.data.numerical →
      Z ∈ maximalMembers (RankSections.excessive (B := B) U S) ∧ Z ∈ optima (U).data.e univ) ∧
      (Z ∉ A.data.numerical → Z ∈ optima (U).data.e D) := by
  have hs : Z ∈ A.data.special := hz.1.elim (fun hh => hh.1) (fun hh => hh.1)
  have hm : ∀ Y ∈ A.data.numerical, ¬ Z < Y := fun Y hy => hz.2 Y (Or.inl hy)
  obtain ⟨hu, hi⟩ := h.inherit hl hc ha hs he hm hd
  have hdif (Y : Subvariety B.X) (hzy : Z ≤ Y) :
      A.data.e Y - A.data.e Z = (U).data.e Y - (U).data.e Z := by
    have ht := hi Y hzy
    simp only [Variation.source_defect_sdim]
    omega
  have transfer (E : Set (Subvariety B.X)) (ho : Z ∈ optima A.data.e E) : Z ∈ optima (U).data.e E := by
    refine ⟨ho.1, fun Y hy hlt => ?_⟩
    have ht := hdif Y hlt.le
    have hh := ho.2 Y hy hlt
    omega
  refine ⟨hu, fun hn => ?_, fun hn => ?_⟩
  · have ht := hdif S (le_whole Z)
    have hd' : A.data.e Z < A.data.e S := by
      have hδ : A.data.δ Z < A.data.δ S := hn.2
      simp only [Variation.source_defect_sdim]
      unfold Data.δ at hδ
      omega
    refine ⟨⟨⟨le_whole Z, by omega⟩, fun Y hy hlt => ?_⟩,
      transfer _ (Data.numerical_maximal_optimal (A.data_bounds B.smooth) ⟨hn, hm⟩)⟩
    have h₁ := no_larger_excess hs he hm hlt
    have h₂ := hdif Y hlt.le
    have h₃ := hy.2
    omega
  exact transfer D (Data.inside_maximal_optimal (A.data_bounds B.smooth) D
    ⟨hz.1.resolve_left hn, fun Y hy => hz.2 Y (Or.inr hy)⟩)

variable {t : B.X} {Γ : Subgroup (RationalChange r)} (hg : A.monodromyGroup t ≤ Γ)
    (hΓ : A.DomainLevel B.smooth t Γ) (hp : IsProperMap (A.hodgePeriodMap hg B.smooth))
include hΓ hp

omit h hl hc ha in
private theorem atypical_families :
    BKU.atypical A hg = A.data.atypical (inside (A.chosenPeriodMap hg ⁻¹' A.hodgeSingular hg)) := by
  rw [BKU.atypical_eq A hg B.smooth hΓ hp, A.atypicalBySheaf_eq B.smooth hg hΓ,
    A.atypicalByDimension_eq B.smooth hg hΓ, Variation.chosenCombined,
    A.chosenImageNumerical_eq, A.imageNumerical_eq_smooth B.smooth, A.pathSpecial_eq_smooth B.smooth]
  ext Y
  simp only [mem_union, mem_setOf_eq, Data.atypical, mem_inter_iff, image_subset_iff, inside]

/-- This bound covers both clauses of atypicality. In particular it
excludes all maximal singletons when the source dimension exceeds
both the profile bound and the period dimension of the remaining slots. -/
theorem ProfileBound.bku_codimension (hz : Z ∈ maximalMembers (BKU.atypical A hg))
    (he : sdim S - sdim Z = A.data.p S - A.data.p Z) :
    sdim S - sdim Z ≤ max d ((U).data.p S - (U).data.p Z) := by
  rcases le_or_gt (sdim S - sdim Z) d with hd|hd
  · exact hd.trans (le_max_left ..)
  rw [atypical_families hg hΓ hp] at hz
  have ht := (h.inherit_optima hl hc ha hz he hd).1
  have hi := ((U).inequalities_of_closed B.smooth ((U).closedTransported B.smooth) ht (le_whole Z)).1
  exact (show sdim S - sdim Z ≤ (U).data.p S - (U).data.p Z by omega).trans (le_max_right ..)

/-- Either a smaller remaining period dimension or finiteness of
optima for the remaining slots controls the period-zero members
without excess fiber dimension. -/
theorem ProfileBound.finite_expected_flat (hd : d < A.data.p S)
    (hu : (U).data.p S < A.data.p S ∨ (U).FiniteOptima) :
    {Z ∈ maximalMembers (BKU.atypical A hg) | A.data.p Z = 0 ∧ sdim Z + A.data.p S = sdim S}.Finite := by
  rcases hu with hu|hu
  · refine finite_empty.subset ?_
    rintro Y ⟨hy, h₀, he⟩
    have hi := h.bku_codimension hl hc ha hg hΓ hp hy (by omega)
    have hn : 0 ≤ (U).data.p Y := Int.natCast_nonneg _
    omega
  let D := A.chosenPeriodMap hg ⁻¹' A.hodgeSingular hg
  have he : inside (univ : Set B.X) = univ := eq_univ_of_forall (fun _ => subset_univ _)
  have hf : (optima (U).data.e univ).Finite := by rw [←he]; exact hu _ isClosed_univ
  refine (hf.union (hu D (A.domainGeometry B.smooth hg hΓ).2.1)).subset ?_
  rintro Y ⟨hy, h₀, he'⟩
  rw [atypical_families hg hΓ hp] at hy
  obtain ⟨_, h₁, h₂⟩ := h.inherit_optima hl hc ha hy (by omega) (by omega)
  by_cases hn : Y ∈ A.data.numerical
  · exact Or.inl (h₁ hn).2
  exact Or.inr (h₂ hn)

/-- In period dimension two there are only finitely many period-zero
maximal atypical members, including those selected by singularities
and those in fibers of larger than expected dimension. -/
theorem ProfileBound.finite_flat_two (hd : d ≤ 1) (hp' : A.data.p S = 2)
    (hu : (U).data.p S ≤ 1 ∨ (U).FiniteOptima) :
    {Z ∈ maximalMembers (BKU.atypical A hg) | A.data.p Z = 0}.Finite := by
  have hf := h.finite_expected_flat hl hc ha hg hΓ hp (by omega)
    (hu.imp_left (fun hh => show (U).data.p S < A.data.p S by omega))
  refine (hf.union (finite_contracted_divisors A hp'.ge)).subset ?_
  rintro Y ⟨hy, h₀⟩
  obtain ⟨hs, hlt⟩ := (atypical_bounds A hg hΓ hp).2 hy.1
  have hi := (A.inequalities_of_closed B.smooth (A.closedTransported B.smooth) hs hlt.le).1
  have hh := sdim_strictMono B.smooth.1 hlt
  by_cases he : sdim Y + A.data.p S = sdim S
  · exact Or.inl ⟨hy, h₀, he⟩
  exact Or.inr ⟨by omega, h₀⟩

/-- At a proper level the residual numerical problem passes to the
remaining slots whenever their period dimension does not exceed the
original one. A residual member forces equality of these dimensions. -/
theorem ProfileBound.inherit_residual (hd : d < A.data.p S)
    (hu : (U).data.p S ≤ A.data.p S) (hz : Z ∈ maximalMembers (BKU.atypical A hg))
    (hr : Z ∈ RankSections.residual (B := B) A) :
    (U).data.p S = A.data.p S ∧ Z ∈ RankSections.residual (B := B) U ∧
      Z ∈ maximalMembers (U).data.numerical ∧ Z ∈ optima (U).data.e univ := by
  rw [atypical_families hg hΓ hp] at hz
  obtain ⟨hn, h₀, hc'⟩ := hr
  obtain ⟨hs, hm, _⟩ := h.inherit_optima hl hc ha hz (by omega) (by omega)
  obtain ⟨hex, ho⟩ := hm hn
  have bounds {T : Subvariety B.X} (ht : T ∈ (U).data.special) :=
    ((U).inequalities_of_closed B.smooth ((U).closedTransported B.smooth) ht (le_whole T)).1
  have hi := bounds hs
  have hp₀ : 0 ≤ (U).data.p Z := Int.natCast_nonneg _
  have hz' : Z ∈ (U).data.numerical := by
    refine ⟨hs, ?_⟩
    have he := hex.1.2
    simp only [Variation.source_defect_sdim] at he
    change (U).data.a Z - (U).data.p Z < (U).data.a S - (U).data.p S
    omega
  refine ⟨by omega, ⟨hz', by omega, by omega⟩, ⟨hz', fun Y hy hlt => hex.2 Y ⟨le_whole _, ?_⟩ hlt⟩, ho⟩
  have hb := bounds hy.1
  have hh : (U).data.a Y - (U).data.p Y < (U).data.a S - (U).data.p S := hy.2
  simp only [Variation.source_defect_sdim]
  omega

/-- A singleton has expected fiber dimension whenever it is special. -/
theorem ProfileBound.no_maximal_points (hd : d < sdim S) (hu : (U).data.p S < sdim S)
    (x : B.X) : point x ∉ maximalMembers (BKU.atypical A hg) := by
  intro hx
  obtain ⟨hs, _⟩ := (atypical_bounds A hg hΓ hp).2 hx.1
  have hi := (A.inequalities_of_closed B.smooth (A.closedTransported B.smooth) hs (le_whole _)).1
  have hv := A.period_le_sdim S
  have hz := B.point_dim x
  have h₀ := A.period_point x
  have ht := h.bku_codimension hl hc ha hg hΓ hp hx (by omega)
  rw [(U).period_point] at ht
  omega

end
end ZilberPink.Coordinates.OrbitLoss
