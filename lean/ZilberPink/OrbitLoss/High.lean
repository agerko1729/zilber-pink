import ZilberPink.OrbitLoss.Products
import ZilberPink.BKUAnchorArithmeticBound
import ZilberPink.FrozenPowerPeriod
import ZilberPink.OrbitLoss.Factors
import ZilberPink.OrbitLoss.Representations

/-!
# Strict drops above adjoint Hodge level two

Enlarge a subvariety to a special one of the same orbit dimension.
If the loss does not exceed its codimension in the base, the
generic algebra is horizontal modulo the point algebra at a point
of maximal rank. A strict drop above level two rules this out.
The argument for a relative drop uses level greater than one.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set WeightedVariation PairLoss
noncomputable section

variable {B : ModelObj} {r : ℕ} {w : ℤ} {z : B.X} {Z : Subvariety B.X}
local notation "Y" => whole B.X
local notation "W" => WeightedVariation B.M w

private theorem special_drop (V : Variation B.M r)
    (hn : ∀ T : Subvariety B.X, Z ≤ T → V.data.a T = V.data.a Z →
      ∀ x ∈ (T : Set B.X), V.pointOrbitRank x = V.data.a T →
        ¬ lieSpace (V.rational_genericGroup B.smooth x) ≤
          V.pointLieSpace x ⊔ horizontalSpace V.label (V.H x x)) :
    ∃ T ∈ V.data.special, Z ≤ T ∧ V.data.a T = V.data.a Z ∧ V.data.e T < V.data.e Y := by
  obtain ⟨T, hT, hle, hg⟩ := Data.exists_special (V.data_bounds B.smooth) Z
  have ha := (V.domain_eq_smooth B.smooth hle hg.symm).symm
  refine ⟨T, hT, hle, ha, ?_⟩
  by_contra! he
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim] at he
  obtain ⟨x, hx, hr, hh⟩ := horizontal_of_special (B := B) V hT (by omega)
  exact hn T hle ha x hx hr hh

/-- Enlarge any strict specialization to a special subvariety
of the same rank and strictly smaller source defect. -/
theorem drop_of_level (V : Variation B.M r) (hn : MonodromyLevelAboveTwo (B := B) V z)
    (hd : V.data.a Z < V.data.a Y) :
    ∃ T ∈ V.data.special, Z ≤ T ∧ V.data.a T = V.data.a Z ∧ V.data.e T < V.data.e Y := by
  obtain ⟨T, hs, hle, hg⟩ := V.exists_special_above B.smooth.1 Z
  have ha := V.domain_eq_smooth B.smooth hle hg.symm
  have ht : T < Y := lt_of_le_of_ne (le_whole _) (fun h => by rw [h] at ha; exact hd.ne ha)
  exact ⟨T, hs, hle, ha.symm, strict_of_level V hn hs ht⟩

/-- If the first summand keeps its rank and the pair loses more than
the second summand, level greater than one on the first suffices.
The second summand can have any level. -/
theorem relative_drop (U V : W) (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hn : ¬ LevelAtMostOne (B := B) U.V) (ho : U.V.data.a Z = U.V.data.a Y)
    (hd : loss V Z Y < loss (U.plus V) Z Y) :
    ∃ T ∈ (U.plus V).V.data.special, Z ≤ T ∧ (U.plus V).V.data.a T = (U.plus V).V.data.a Z ∧
      (U.plus V).V.data.e T < (U.plus V).V.data.e Y := by
  refine special_drop (B := B) (U.plus V).V fun T hle ha x hx hr hh => ?_
  have hu := (MovingField.left U V).max_of_max B.smooth hx hr
  have hv := (MovingField.right U V).max_of_max B.smooth hx hr
  have hu' := U.V.domain_mono hle
  have hu'' := U.V.domain_mono (le_whole T)
  have hv' := V.V.domain_mono hle
  unfold loss at hd
  exact hn (level_of_relative_pair_drop (B := B) U V hf hs (by omega) (by omega) hh)

private theorem optimal_cover (V : Variation B.M r)
    (hf : (optima V.data.e (inside (Y : Set B.X))).Finite)
    (h : MonodromyLevelAboveTwo (B := B) V z) :
    ∃ S : Set (Subvariety B.X), S.Finite ∧ (∀ T ∈ S, V.data.a T < V.data.a Y) ∧
      strictDrops (B := B) V = locus S := by
  let S := {T ∈ optima V.data.e (inside (Y : Set B.X)) | V.data.e T < V.data.e Y}
  have inc := sdim_strictMono B.smooth.1
  have hs (T) (ht : T ∈ S) : V.data.a T < V.data.a Y := by
    have hd := inc.monotone (le_whole T)
    have he := ht.2
    simp only [Variation.source_defect_sdim] at he
    omega
  refine ⟨S, hf.subset (fun _ h => h.1), hs, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨T, _, hle, _, he⟩ := drop_of_level V h ((V.domain_point x).trans_lt hx)
    obtain ⟨R, hr, htr, he'⟩ := exists_optimal_above sdim V.data.e (inside (Y : Set B.X)) (sdim Y)
      (fun _ h => inc.monotone h) (fun _ _ _ _ h => inc h) (le_whole T)
    exact mem_iUnion₂.mpr ⟨R, ⟨hr, he'.trans_lt he⟩, htr (hle rfl)⟩
  intro hx
  obtain ⟨T, hT, hx⟩ := mem_iUnion₂.mp hx
  exact ((V.domain_isGreatest T).2 ⟨x, hx, rfl⟩).trans_lt (hs T hT)

private theorem proper (V : Variation B.M r) : strictDrops (B := B) V ⊂ univ := by
  obtain ⟨x, _, he⟩ := (V.domain_isGreatest Y).1
  exact lt_iff_le_not_ge.mpr ⟨subset_univ _, fun h => he.not_lt (h (mem_univ x))⟩

/-- If every simple rational monodromy ideal has level at least
three, finiteness of source optima on the whole base makes the
entire strict-drop locus Zariski closed and proper. -/
theorem closed_of_level (V : Variation B.M r) (hn : MonodromyLevelAboveTwo (B := B) V z)
    (h : (optima V.data.e (inside (Y : Set B.X))).Finite) :
    IsClosed (strictDrops (B := B) V) ∧ strictDrops (B := B) V ⊂ univ := by
  refine ⟨?_, proper (B := B) V⟩
  obtain ⟨S, hS, _, he⟩ := optimal_cover (B := B) V h hn
  rw [he]
  exact hS.isClosed_biUnion fun T _ => T.isClosed

/-- The common bound works for all strict drops, also those where
a single slot loses rank. Pairs can use the same slot twice. -/
theorem high_list_bound (L : List W)
    (hh : ∀ U ∈ L, MonodromyLevelAboveTwo (B := B) U.V z)
    (hf : ∀ U ∈ L, ∀ V ∈ L, (optima (U.plus V).V.data.e (inside (Y : Set B.X))).Finite) :
    PairProjector.Bound (B := B) L Y (strictDrops (B := B) (sum L).V) := by
  classical
  let D := fun U V : W => strictDrops (B := B) (U.plus V).V
  have he : strictDrops (B := B) (sum L).V = ⋃ U ∈ L.toFinset, ⋃ V ∈ L.toFinset, D U V := by
    ext x
    simp only [mem_iUnion, List.mem_toFinset, exists_prop, D, strictDrops, mem_setOf_eq,
      ← Variation.domain_point]
    exact PairDrop.lt_iff (B := B) L (le_whole (point x))
  rw [he]
  apply PairProjector.Bound.biUnion L.toFinset.finite_toSet
  intro U hu
  apply PairProjector.Bound.biUnion L.toFinset.finite_toSet
  intro V hv
  have hu' := List.mem_toFinset.mp hu
  have hv' := List.mem_toFinset.mp hv
  obtain ⟨S, hS, hs, heq⟩ := optimal_cover (B := B) (U.plus V).V (hf U hu' V hv')
    (monodromy_above_directSum U.V V.V (U.weight.trans V.weight.symm) (hh U hu') (hh V hv'))
  change PairProjector.Bound (B := B) L Y (strictDrops (B := B) (U.plus V).V)
  rw [heq]
  refine PairProjector.Bound.biUnion hS fun T hT => ?_
  apply PairProjector.of_orbit_drop (B := B) (le_whole T)
  exact (PairDrop.lt_iff (B := B) L (le_whole T)).mpr ⟨U, hu', V, hv', hs T hT⟩

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Which factors can contribute at the expected source codimension?

At such a special subvariety, one can discard every full simple
moving factor of level greater than two. At level two, one can
discard those that retain their individual orbit dimensions.
The subvariety remains special, with unchanged orbit codimension.
None of these assertions compares singularities of period images.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Classical PairLoss Set WeightedVariation IrreducibleFactors
noncomputable section

variable {B : ModelObj} {r s : ℕ} {w : ℤ} {x z : B.X} {Z : Subvariety B.X}
local notation "Y" => whole B.X
local notation "W" => WeightedVariation B.M w

private abbrev HorizontalMod (V : Variation B.M r) (t : B.X) :=
  lieSpace (V.rational_genericGroup B.smooth t) ≤
    V.pointLieSpace t ⊔ horizontalSpace V.label (V.H t t)

private theorem delete_slot {V : Variation B.M r} {U T : W}
    (hu : V.LocalHodgeRepresentation U.V) (ht : V.LocalHodgeRepresentation T.V)
    (hx : x ∈ (Z : Set B.X)) (he : V.pointOrbitRank x = V.data.a Z)
    (hg : HorizontalMod (B := B) V x)
    (hd : Higher (B := B) z U 2 ∨ Higher (B := B) z U 1 ∧ U.V.data.a Z = U.V.data.a Y) :
    loss (U.plus T) Z Y = loss T Z Y := by
  have ho := hu.max_of_max B.smooth hx he
  have hp : Higher (B := B) z U 1 ∧ U.V.pointOrbitRank x = U.V.data.a Y := by
    rcases hd with h|h
    · have hn : ¬LevelAtMost (B := B) U.V 1 := fun h' =>
        h.higher fun y A ha i j hij => h' y A ha i j (lt_trans (by norm_num) hij)
      refine ⟨⟨h.full, h.simple, hn⟩, ?_⟩
      apply le_antisymm (ho.le.trans (U.V.domain_mono (le_whole _)))
      by_contra! hlt
      exact h.higher (level_of_horizontal_drop U.V h.full h.simple hlt (horizontal_representation hu hg))
    exact ⟨h.1, ho.trans h.2⟩
  have hm := representation_pair hu ht
  have hj := hm.max_of_max B.smooth hx he
  have hr := ht.max_of_max B.smooth hx he
  refine le_antisymm ?_ (loss_le T (U.plus T) (le_whole _) (MovingField.right U T))
  by_contra! hl
  unfold loss at hl
  exact hp.1.higher (level_of_relative_pair_drop U T hp.1.full hp.1.simple hp.2
    (by omega) (horizontal_representation hm hg))

private theorem special_of_same_loss {V : Variation B.M r} {U : Variation B.M s}
    (h : V.LocalHodgeRepresentation U) (hZ : Z ∈ V.data.special)
    (he : V.data.a Y - V.data.a Z = U.data.a Y - U.data.a Z) : Z ∈ U.data.special := by
  intro T hT ht
  have hd := U.domain_eq_smooth B.smooth hT.le ht.symm
  have hinc := h.increment B.smooth (le_whole T)
  have hl := V.domain_mono hT.le
  exact hZ T hT (V.group_eq_of_domain_eq_smooth B.smooth hT.le (by omega)).symm

theorem special_sublist {V : Variation B.M r} (L : List W) (K : Finset W)
    (hL : V.LocalHodgeRepresentation (sum L).V)
    (he : V.data.a Y - V.data.a Z = loss (sum L) Z Y)
    (hK : K ⊆ L.toFinset)
    (hh : ∀ U ∈ L, U ∉ K →
      Higher (B := B) z U 2 ∨ Higher (B := B) z U 1 ∧ U.V.data.a Z = U.V.data.a Y)
    (hZ : Z ∈ V.data.special) (hd : V.data.e Y ≤ V.data.e Z) :
    Z ∈ (sum K.toList).V.data.special ∧ V.data.a Y - V.data.a Z = score Z Y K := by
  simp only [Variation.source_defect_sdim] at hd
  obtain ⟨x, hx, hr, hg⟩ := horizontal_of_special V hZ (by omega)
  have rep (U : W) (hu : U ∈ L.toFinset) : V.LocalHodgeRepresentation U.V :=
    hL.trans (quotient_of_mem (List.mem_toFinset.mp hu)).representation
  have reps (T : Finset W) (ht : T ⊆ L.toFinset) : V.LocalHodgeRepresentation (sum T.toList).V :=
    representation_sum _ fun U hu => rep U (ht (Finset.mem_toList.mp hu))
  have drop (S : Finset W) (hs : S ⊆ L.toFinset \ K) :
      score Z Y (S ∪ K) = score Z Y K := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.empty_union]
    | @insert U T _ ih =>
      obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp (hs (Finset.mem_insert_self ..))
      have hT := (Finset.subset_insert U T).trans hs
      have hd' := delete_slot (rep U hu) (reps (T ∪ K)
        (Finset.union_subset (hT.trans Finset.sdiff_subset) hK)) hx hr hg (hh U (List.mem_toFinset.mp hu) hn)
      have h' := score_list (le_whole Z) (U :: (T ∪ K).toList)
      rw [List.toFinset_cons, Finset.toList_toFinset] at h'
      rw [Finset.insert_union]
      exact (h'.trans hd').trans (ih hT)
  have h := drop (L.toFinset \ K) (fun _ h => h)
  rw [Finset.sdiff_union_of_subset hK, score_list (le_whole Z)] at h
  exact ⟨special_of_same_loss (reps K hK) hZ (he.trans h), he.trans h⟩

/-- For a neat variation one stationary summand and a fixed list of
level at most two suffice to detect every special subvariety whose
orbit loss does not exceed its codimension in the base. -/
theorem neat_special {V : Variation B.M r} (hn : NeatLevel (V.monodromyGroup z)) :
    ∃ (K : Finset (WeightedVariation B.M 0)) (C : WeightedVariation B.M 0),
      (∀ U ∈ K, NeatFactor (B := B) z U ∧ LevelAtMostTwo (B := B) U.V) ∧
      C.V.data.p Y = 0 ∧ V.LocalHodgeRepresentation (sum (insert C K).toList).V ∧
      ∀ T ∈ V.data.special, V.data.e Y ≤ V.data.e T →
        T ∈ (sum (insert C K).toList).V.data.special ∧
          V.data.a Y - V.data.a T = score T Y (insert C K) := by
  obtain ⟨L, C, hL, hC, h⟩ := neat_list (B := B) hn
  let K := L.toFinset.filter (fun U => LevelAtMostTwo (B := B) U.V)
  have hk : insert C K ⊆ (L ++ [C]).toFinset := by
    rw [List.toFinset_append]
    exact Finset.insert_subset (Finset.mem_union_right _ (by simp))
      ((Finset.filter_subset _ _).trans Finset.subset_union_left)
  have hm := h.represents
  refine ⟨K, C, ?_, hC, hm.trans (representation_sum _ fun _ hu =>
    (quotient_of_mem (List.mem_toFinset.mp (hk (Finset.mem_toList.mp hu)))).representation), ?_⟩
  · intro U hu
    obtain ⟨hu, ht⟩ := Finset.mem_filter.mp hu
    exact ⟨hL U (List.mem_toFinset.mp hu), ht⟩
  intro T hT hd
  have he := congrArg₂ (· - ·) (h.orbit Y) (h.orbit T)
  apply special_sublist (B := B) (z := z) (L ++ [C]) (insert C K) hm he hk _ hT hd
  intro U hu hv
  have hu' : U ∈ L := (List.mem_append.mp hu).resolve_right fun hc =>
    hv (Finset.mem_insert.mpr (.inl (List.mem_singleton.mp hc)))
  have hf := hL U hu'
  exact .inl ⟨hf.full, hf.simple, fun hl => hv (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu', hl⟩))⟩

/-- If all moving slots have level above two, every proper special
subvariety has strictly smaller source defect, even with a stationary
part of arbitrary rank and weight compatible with the slots. -/
theorem high_special {V : Variation B.M r} (L : List W) (C : W)
    (hh : ∀ U ∈ L, Higher (B := B) z U 2) (hc : C.V.data.p Y = 0)
    (h : SpinSweep.Preserves (B := B) V.asWeighted (sum (L ++ [C])))
    (hZ : Z ∈ V.data.special) (ht : Z < Y) : V.data.e Z < V.data.e Y := by
  by_contra! hd
  have he := congrArg₂ (· - ·) (h.orbit Y) (h.orbit Z)
  have hK : {C} ⊆ (L ++ [C]).toFinset := by simp
  have hr := (special_sublist (B := B) (z := z) (L ++ [C]) {C} h.represents he hK
    (fun U hu hv => Or.inl (hh U ((List.mem_append.mp hu).resolve_right (by simpa using hv)))) hZ hd).2
  have hl := V.domain_lt_of_special_smooth B.smooth hZ ht
  obtain ⟨x, hx, _⟩ := (C.V.domain_isGreatest Z).1
  have h₀ := stationary (B := B) x C hc
  rw [score_singleton (le_whole _), loss] at h₀ hr
  have ho := C.V.domain_mono (show point x ≤ Z from singleton_subset_iff.mpr hx)
  change V.data.a Y - V.data.a Z = _ at hr
  omega

end
end ZilberPink.Coordinates.OrbitLoss
