import ZilberPink.OrbitLoss.Factors
import ZilberPink.OrbitLoss.Separation

/-!
# Minimal witnesses for a strict excess

Generic orbit dimensions add on every subset of a minimal witness
in rationally simple factors. A member giving no generic increment
can be deleted without changing any orbit, even after more factors
are adjoined.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Classical Set WeightedVariation SpinSweep PairLoss IrreducibleFactors
noncomputable section
variable {B : ModelObj} {w : ℤ} {z : B.X}
local notation "W" => WeightedVariation B.M w
local notation "Y" => whole B.X

private theorem independent_or_redundant (U V : W) (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z))) :
    (U.plus V).V.data.a Y = U.V.data.a Y + V.V.data.a Y ∨
      Preserves (B := B) (U.plus V) V := by
  obtain ⟨x, hx, hg⟩ := ((U.plus V).V.domain_isGreatest Y).1
  have hl := (MovingField.left U V).max_of_max B.smooth hx hg
  have hr := MovingField.right U V
  have hv := hr.max_of_max B.smooth hx hg
  rcases simple_increment U V hf hs hl with he|he
  · right
    refine ⟨hr, fun T => ?_⟩
    have := hr.orbit_le T
    have := hr.increment B.smooth (le_whole T)
    omega
  left
  omega

/-- Additivity concerns orbit dimensions, including on all sublists.
The period dimensions need not add. -/
def Additive (H : Finset W) : Prop :=
  ∀ L : List W, L.toFinset ⊆ H → L.Nodup →
    (sum L).V.data.a Y = (L.map (fun U => U.V.data.a Y)).sum

theorem additive_of_minimal {H : Finset W} {Z : Subvariety B.X}
    (hf : ∀ U ∈ H, U.V.FullMonodromyLie B.smooth z ∧
      NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hm : ∀ K ⊂ H, score Z Y K < score Z Y H) : Additive (B := B) H := by
  intro L
  induction L with
  | nil =>
    intro _ _
    obtain ⟨x, _, he⟩ := ((empty B.M w).V.domain_isGreatest Y).1
    change (empty B.M w).V.data.a Y = 0
    rw [←he]
    apply Filtered.rank_eq_zero_of_le
    intro T _
    rw [Subsingleton.elim (α := Mat 0) T 0]
    exact Submodule.zero_mem _
  | cons U L ih =>
    intro hs hn
    rw [List.toFinset_cons] at hs
    have hu := hs (Finset.mem_insert_self ..)
    have hL := (Finset.subset_insert U L.toFinset).trans hs
    rcases independent_or_redundant U (sum L) (hf U hu).1 (hf U hu).2 with he | hd
    · exact he.trans (congrArg (U.V.data.a Y + ·) (ih hL hn.of_cons))
    let T := (H.erase U).toList
    have hk : L.toFinset ⊆ H.erase U := by
      intro V hv
      exact Finset.mem_erase.mpr ⟨fun e => hn.notMem (e ▸ List.mem_toFinset.mp hv), hL hv⟩
    have he : (L ++ T).toFinset = H.erase U := by
      rw [List.toFinset_append, Finset.toList_toFinset, Finset.union_eq_right.mpr hk]
    have he' : ((U::L) ++ T).toFinset = H := by
      rw [List.cons_append, List.toFinset_cons, he, Finset.insert_erase hu]
    have same : Preserves (B := B) (sum ((U::L) ++ T)) (sum (L ++ T)) := by
      rw [sum_append, sum_append]
      exact hd.plus ⟨.refl _, fun _ => rfl⟩
    have hlt := hm (H.erase U) (Finset.erase_ssubset hu)
    rw [←he, ←he', score_list (le_whole Z), score_list (le_whole Z)] at hlt
    unfold loss at hlt
    rw [same.orbit, same.orbit] at hlt
    exact (lt_irrefl _ hlt).elim

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Selecting witnesses by adjoint Hodge level

At a point where the joint orbit loses more than the base dimension,
either a collection of level at most two has the same excess or a
single higher-level factor or pair has a strict loss. In the latter
case two slots are needed only when both retain their ranks but
contribute just one of their equal orbit dimensions jointly.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Classical Set WeightedVariation IrreducibleFactors PairLoss PairProjector
noncomputable section
variable {B : ModelObj} {x z : B.X} {d : ℕ}
local notation "W" => WeightedVariation B.M 0
local notation "Y" => whole B.X
local notation "f" => score (w := 0) (point x) Y

/-- Minimality is with respect to strict loss. -/
def firstDrops (H : Finset W) : Set B.X :=
  {t | 0 < score (point t) Y H ∧ ∀ J ⊂ H, score (point t) Y J = 0}

/-- Equal generic orbit dimensions and equal maximum absolute
adjoint degrees, with no condition on multiplicities. These requirements are automatic on singletons. -/
def SameProfile (H : Finset W) : Prop :=
  ∀ U ∈ H, ∀ V ∈ H, U.V.data.a Y = V.V.data.a Y ∧
    ∀ k, LevelAtMost (B := B) U.V k ↔ LevelAtMost (B := B) V.V k

private theorem first_size {H : Finset W} (hx : x ∈ firstDrops (B := B) H) :
    H.Nonempty ∧ H.card ≤ 2 := by
  have he : (sum H.toList).V.data.a (point x) < (sum H.toList).V.data.a Y :=
    sub_pos.mp hx.1
  obtain ⟨U, hu, V, hv, hpair⟩ := (PairDrop.lt_iff (B := B) H.toList (le_whole _)).mp he
  have hp : 0 < f {U, V} := by
    rw [score_pair (le_whole _)]
    exact sub_pos.mpr hpair
  have hsub : {U, V} ⊆ H := Finset.insert_subset (Finset.mem_toList.mp hu)
    (Finset.singleton_subset_iff.mpr (Finset.mem_toList.mp hv))
  have eq : {U, V} = H := by
    by_contra h
    exact hp.ne' (hx.2 _ (ssubset_of_subset_of_ne hsub h))
  refine ⟨⟨U, Finset.mem_toList.mp hu⟩, ?_⟩
  rw [←eq]
  exact Finset.card_insert_le U {V}

private theorem first_pair {H : Finset W} (hx : x ∈ firstDrops (B := B) H)
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U)
    {U V : W} (hu : U ∈ H) (hv : V ∈ H) (hne : U ≠ V) :
    f H = U.V.data.a Y ∧ ∀ k, LevelAtMost (B := B) V.V k → LevelAtMost (B := B) U.V k := by
  have hsub : {U, V} ⊆ H := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have heq : {U, V} = H := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair hne]; exact (first_size hx).2)
  have hs (A : W) (ha : A ∈ H) : f {A} = 0 := by
    apply hx.2 {A}
    refine ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr ha) fun he => ?_
    have hh := congrArg Finset.card (he.trans heq.symm)
    rw [Finset.card_singleton, Finset.card_pair hne] at hh
    omega
  have h₀ : f ∅ = 0 := hx.2 _ (Finset.empty_ssubset.mpr (first_size hx).1)
  have hp : 0 < f {U, V} := heq.symm ▸ hx.1
  have h := hf U hu
  have hj : f {U, V} - f {V} = U.V.data.a Y :=
    simple_jump (x := x) U V ∅ h.full h.simple ((hs U hu).trans h₀.symm) ((hs V hv).symm ▸ hp)
  rw [heq, hs V hv, sub_zero] at hj
  refine ⟨hj, fun k hV => ?_⟩
  by_contra hU
  have ho := hs U hu
  rw [score_singleton (le_whole _), loss, Variation.domain_point] at ho
  have ha := mixed_pair_of_level (x := x) U V h.full h.simple hU hV (by omega)
  exact hp.ne' (ha.trans (hs V hv))

private theorem first_profile {H : Finset W} (hx : x ∈ firstDrops (B := B) H)
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U) : SameProfile (B := B) H := by
  intro U hu V hv
  by_cases he : U = V
  · subst V
    exact ⟨rfl, fun _ => Iff.rfl⟩
  have hU := first_pair hx hf hu hv he
  have hV := first_pair hx hf hv hu (Ne.symm he)
  exact ⟨hU.1.symm.trans hV.1, fun k => ⟨hV.2 k, hU.2 k⟩⟩

/-- One higher-level system, or two of equal orbit dimension
and equal adjoint level. -/
def HighCase (H : Finset W) : Prop :=
  H.Nonempty ∧ H.card ≤ 2 ∧ SameProfile (B := B) H ∧
    ∀ U ∈ H, ¬ LevelAtMostTwo (B := B) U.V

def LowCase (z : B.X) (d : ℕ) (H : Finset W) : Prop :=
  sizeTest (B := B) z d H ∧ (d:ℤ) < (sum H.toList).V.data.a Y ∧
    ∀ U ∈ H, LevelAtMostTwo (B := B) U.V

private theorem select_first {H : Finset W} (hh : ∀ U ∈ H, Higher (B := B) z U 2)
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U) (hg : f H ≠ 0) :
    ∃ S ⊆ H, HighCase (B := B) S ∧ x ∈ firstDrops (B := B) S := by
  have nonneg (S : Finset W) : 0 ≤ f S :=
    sub_nonneg.mpr ((sum _).V.domain_mono (le_whole _))
  let F := H.powerset.filter (fun T => 0 < f T)
  have hp : F.Nonempty := ⟨H, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun _ h => h), lt_of_le_of_ne (nonneg H) (Ne.symm hg)⟩⟩
  obtain ⟨S, hs, hm⟩ := F.exists_min_image Finset.card hp
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hs
  have hS := Finset.mem_powerset.mp hs
  have ht : x ∈ firstDrops (B := B) S := by
    refine ⟨he, fun T hT => le_antisymm ?_ (nonneg T)⟩
    by_contra! hp'
    exact (Finset.card_lt_card hT).not_ge (hm T (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hT.1.trans hS), hp'⟩))
  have hpr := first_profile ht (fun U hu => hf U (hS hu))
  obtain ⟨hn, hc⟩ := first_size ht
  exact ⟨S, hS, ⟨hn, hc, hpr, fun U hu => (hh U (hS hu)).higher⟩, ht⟩

theorem select_by_level (hd : 0 < d) (he : sdim Y = d) (L : List W)
    (hf : ∀ U ∈ L, NeatFactor (B := B) z U)
    (hx : x ∈ PointExcess.drops False (sum L).V Y 1) :
    ∃ H ⊆ L.toFinset, Additive (B := B) H ∧
      ((HighCase (B := B) H ∧ x ∈ firstDrops (B := B) H) ∨
        (LowCase (B := B) z d H ∧ x ∈ minimalDrops (B := B) d H)) := by
  let H := L.toFinset.filter (fun U => ¬LevelAtMostTwo (B := B) U.V)
  let K := L.toFinset.filter (fun U => LevelAtMostTwo (B := B) U.V)
  have hh (U) (hu : U ∈ H) : Higher (B := B) z U 2 := by
    obtain ⟨hu, ht⟩ := Finset.mem_filter.mp hu
    have hg := hf U (List.mem_toFinset.mp hu)
    exact ⟨hg.full, hg.simple, ht⟩
  have hl (U) (hu : U ∈ K) : LevelAtMostTwo (B := B) U.V := (Finset.mem_filter.mp hu).2
  have union : H ∪ K = L.toFinset := by
    ext U
    by_cases h : LevelAtMostTwo (B := B) U.V <;> simp [H, K, h]
  have add (S : Finset W) (hs : S ⊆ L.toFinset) (hm : ∀ T ⊂ S, f T < f S) :
      Additive (B := B) S := by
    apply additive_of_minimal (z := z) _ hm
    intro U hu
    have hg := hf U (List.mem_toFinset.mp (hs hu))
    exact ⟨hg.full, hg.simple⟩
  by_cases hg : f H ≠ 0
  · obtain ⟨S, hS, hc, ht⟩ := select_first hh
      (fun U hu => hf U (List.mem_toFinset.mp (Finset.mem_filter.mp hu).1)) hg
    have hs : S ⊆ L.toFinset := hS.trans (Finset.filter_subset _ _)
    exact ⟨S, hs, add S hs (fun T hT => (ht.2 T hT).trans_lt ht.1), .inl ⟨hc, ht⟩⟩
  have eq := loss_eq_low x H K ∅ hh hl (by rw [Finset.union_empty]; exact not_ne_iff.mp hg)
  simp only [Finset.union_empty, union] at eq
  have hK : K ⊆ L.toFinset := Finset.filter_subset _ _
  have hex : x ∈ PointExcess.drops False (sum K.toList).V Y 1 := by
    rw [drops_iff_score _ he, Finset.toList_toFinset, ←eq]
    exact (drops_iff_score _ he).mp hx
  obtain ⟨S, hs, hsize, hm⟩ := select_minimal_matching hd he K.toList
    (fun U hu => (hf U (List.mem_toFinset.mp (hK (Finset.mem_toList.mp hu)))).full) hex
  rw [Finset.toList_toFinset] at hs
  have hp : (d:ℤ) < f S := by
    have ht := (drops_iff_score _ he).mp hm.1.1
    rw [Finset.toList_toFinset] at ht
    omega
  have ha : (d:ℤ) < (sum S.toList).V.data.a Y := by
    rw [score, loss, Variation.domain_point] at hp
    have : 0 ≤ (sum S.toList).V.pointOrbitRank x := Filtered.rank_nonneg _ _
    omega
  exact ⟨S, hs.trans hK, add S (hs.trans hK) (fun T ht => (hm.2 T ht).trans_lt hp),
    .inr ⟨⟨hsize, ha, fun U hu => hl U (hs hu)⟩, hm⟩⟩

end
end ZilberPink.Coordinates.OrbitLoss
