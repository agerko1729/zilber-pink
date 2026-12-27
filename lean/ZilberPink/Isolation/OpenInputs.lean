import ZilberPink.Isolation.ExcludedPairs

/-!
# An open subset where every point of smaller defect is a minimal witness

If the isolated-point test fails, choose a counterexample minimal
in the sum of the input dimension and the number of factors. A slice
excludes positive-dimensional competitors. Proper sublists can be
excluded at the same dimension. The resulting open set is chosen
before taking any field conjugates.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Classical Set IrreducibleFactors WeightedVariation PairLoss
open private relative_all from ZilberPink.Isolation.ExcludedPairs
noncomputable section
variable {B : ModelObj} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X
local notation "Var" => Subvariety B.X

/-- There is an open set meeting the input on which all strict
point defect drops are among the samples being tested. -/
def CoversOpenDrops {r : ℕ} (V : Variation B.M r) (Y : Var) (T : Set B.X) : Prop :=
  ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
    ∀ x ∈ (Y : Set B.X) ∩ O, V.data.e (point x) < V.data.e Y → x ∈ T

def OpenIsolatedNondensity : Prop := IsolatedFactorTest fun B H Y T =>
  CoversOpenDrops (B := B) (sum H.toList).V Y T → ¬ (Y : Set B.X) ⊆ closure T

namespace OpenIsolatedNondensity

/-- At higher levels we have to exclude every strict orbit loss.
At lower levels only strict source defect drops compete. -/
private def events (high : Prop) (H : Finset W) (Y : Var) : Set Var :=
  let V := (sum H.toList).V
  {Z | Z ≤ Y ∧ ((high ∧ V.data.a Z < V.data.a Y) ∨ V.data.e Z < V.data.e Y)}

private theorem drop_open {high : Prop} {H : Finset W}
    (hs : ∀ Z < Y, (sum H.toList).V.data.a Z = (sum H.toList).V.data.a Y →
      ¬ (Z : Set B.X) ⊆ closure (locus (events (B := B) high H Z)))
    (hk : ∀ K ⊂ H, ¬ (Y : Set B.X) ⊆ closure (locus (events (B := B) high K Y))) :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧ ∀ x ∈ (Y : Set B.X) ∩ O,
      (∀ Z ∈ events (B := B) high H Y, x ∈ (Z : Set B.X) → Z = point x) ∧
      ∀ K ⊂ H, point x ∉ events (B := B) high K Y := by
  let V := (sum H.toList).V
  let F := {Z ∈ events (B := B) high H Y | 0 < sdim Z}
  have hF : ¬ (Y : Set B.X) ⊆ closure (locus F) := by
    intro hd
    obtain ⟨C, hc, ha, ht⟩ := exists_dense_slice V (fun _ h => ⟨h.1.1, h.2⟩) hd
    apply hs C hc ha
    refine ht.trans (closure_mono ?_)
    rintro x ⟨_, Z, hZ, T, htc, htz, hx, hdim⟩
    have hl := V.domain_mono htz
    have hh : T ∈ events (B := B) high H C := by
      refine ⟨htc, ?_⟩
      change (high ∧ V.data.a T < V.data.a C) ∨ V.data.e T < V.data.e C
      rcases hZ.1.2 with ⟨h, he⟩ | he
      · exact .inl ⟨h, hl.trans_lt (he.trans_eq ha.symm)⟩
      right
      change V.data.e Z < V.data.e Y at he
      have := sdim_strictMono B.smooth.1 hc
      simp only [Variation.source_defect_sdim] at he ⊢
      omega
    exact mem_iUnion₂.mpr ⟨T, hh, hx⟩
  let I := {K : ↥H.powerset // K.val ⊂ H}
  have avoids (i : I) : ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, point x ∉ events (B := B) high i.val.val Y := by
    refine ⟨(closure (locus (events (B := B) high i.val.val Y)))ᶜ, isClosed_closure.isOpen_compl,
      not_subset.mp (hk _ i.property), ?_⟩
    intro x hx he
    exact hx.2 (subset_closure (mem_iUnion₂.mpr ⟨point x, he, rfl⟩))
  obtain ⟨D, hd, hn, ha⟩ := relative_all avoids
  let G := (closure (locus F))ᶜ
  have hg : IsOpen G := isClosed_closure.isOpen_compl
  refine ⟨G ∩ D, hg.inter hd, Y.isIrreducible.2 _ _ hg hd (not_subset.mp hF) hn, ?_⟩
  rintro x ⟨hx, hxg, hxd⟩
  refine ⟨?_, fun K hK => ha x ⟨hx, hxd⟩ ⟨⟨K, Finset.mem_powerset.mpr hK.1⟩, hK⟩⟩
  intro Z hZ he
  by_contra hh
  have hdim := sdim_strictMono B.smooth.1
    (lt_of_le_of_ne (show point x ≤ Z from singleton_subset_iff.mpr he) (Ne.symm hh))
  rw [B.point_dim] at hdim
  exact hxg (subset_closure (mem_iUnion₂.mpr ⟨Z, ⟨hZ, hdim⟩, he⟩))

private theorem dense_on_open {T O : Set B.X} (ho : IsOpen O) (hne : ((Y : Set B.X) ∩ O).Nonempty)
    (ht : (Y : Set B.X) ⊆ closure T) : (Y : Set B.X) ⊆ closure (T ∩ O) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro D hd he
  obtain ⟨y, hy, hyO, hyD⟩ := Y.isIrreducible.2 _ _ ho hd hne ⟨x, hx, he⟩
  obtain ⟨w, ⟨hwO, hwD⟩, hw⟩ := mem_closure_iff.mp (ht hy) (O ∩ D) (ho.inter hd) ⟨hyO, hyD⟩
  exact ⟨w, hwD, hw, hwO⟩

end OpenIsolatedNondensity
end
end ZilberPink.Coordinates.OrbitLoss

namespace ZilberPink.Coordinates.OrbitLoss.OpenIsolatedNondensity
open Classical Set IrreducibleFactors WeightedVariation PairLoss
open private first_size first_profile from ZilberPink.OrbitLoss.Selection
noncomputable section
variable {B : ModelObj} {z : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

private theorem step (h : OpenIsolatedNondensity) {high : Prop} {H : Finset W}
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U) (ha : Additive (B := B) H)
    (hr : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E)
    (hl : ∀ U ∈ H, high ↔ ¬ LevelAtMostTwo (B := B) U.V)
    (hs : ∀ Z < Y, (sum H.toList).V.data.a Z = (sum H.toList).V.data.a Y →
      ¬ (Z : Set B.X) ⊆ closure (locus (events (B := B) high H Z)))
    (hk : ∀ K ⊂ H, ¬ (Y : Set B.X) ⊆ closure (locus (events (B := B) high K Y))) :
    ¬ (Y : Set B.X) ⊆ closure (locus (events (B := B) high H Y)) := by
  intro hd
  let V := (sum H.toList).V
  obtain ⟨O, ho, hne, hO⟩ := drop_open hs hk
  let D := locus (events (B := B) high H Y) ∩ O
  have hD : (Y : Set B.X) ⊆ closure D := dense_on_open ho hne hd
  have point_event {x : B.X} (hx : x ∈ D) :
      x ∈ (Y : Set B.X) ∩ O ∧ point x ∈ events (B := B) high H Y := by
    obtain ⟨Z, hZ, hzx⟩ := mem_iUnion₂.mp hx.1
    have ht : x ∈ (Y : Set B.X) ∩ O := ⟨hZ.1 hzx, hx.2⟩
    exact ⟨ht, (hO x ht).1 Z hZ hzx ▸ hZ⟩
  have drop_event {x : B.X} (hx : x ∈ (Y : Set B.X) ∩ O)
      (he : V.data.e (point x) < V.data.e Y) : x ∈ D ∧ x ∈ V.maximalDropsIn Y := by
    have hh : point x ∈ events (B := B) high H Y := ⟨singleton_subset_iff.mpr hx.1, .inr he⟩
    exact ⟨⟨mem_iUnion₂.mpr ⟨point x, hh, rfl⟩, hx.2⟩,
      hx.1, he, fun Z hZ ht hu => (hO x hx).1 Z ⟨hZ, .inr hu⟩ ht⟩
  have sample {T : Set B.X} (hT : (Y : Set B.X) ⊆ closure T) : T.Nonempty := by
    obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
    obtain ⟨y, _, hy⟩ := mem_closure_iff.mp (hT hx) univ isOpen_univ (mem_univ _)
    exact ⟨y, hy⟩
  let d := (sdim Y).toNat
  have hy : sdim Y = d := (Int.toNat_of_nonneg (Int.natCast_nonneg _)).symm
  by_cases hh : high
  · have high_samples : D ⊆ firstDrops (B := B) H ∩ isolatedDrops (B := B) V Y := by
      intro x hx
      obtain ⟨hxo, hm⟩ := point_event hx
      have he : V.data.a (point x) < V.data.a Y := by
        rcases hm.2 with ⟨_, hi⟩ | hi
        · exact hi
        change V.data.e (point x) < V.data.e Y at hi
        rw [Variation.source_defect_sdim, Variation.source_defect_sdim, B.point_dim] at hi
        omega
      refine ⟨⟨?_, ?_⟩, hxo.1, V.domain_point x ▸ he,
        fun Z hZ ht hu => (hO x hxo).1 Z ⟨hZ, .inl ⟨hh, hu⟩⟩ ht⟩
      · exact sub_pos.mpr (he.trans_eq hr)
      intro J hj
      have hi := (hO x hxo).2 J hj
      have hle : (sum J.toList).V.data.a Y ≤ (sum J.toList).V.data.a (point x) :=
        le_of_not_gt fun ht => hi ⟨hm.1, .inl ⟨hh, ht⟩⟩
      rw [score, loss, ← rank_eq_subset hr hj.1, le_antisymm hle ((sum J.toList).V.domain_mono hm.1), sub_self]
    have hhigh (U : W) (hu : U ∈ H) : Higher (B := B) z U 2 :=
      ⟨(hf U hu).full, (hf U hu).simple, (hl U hu).mp hh⟩
    have hE := dense_excess_of_level V
      (monodromy_above_sum H.toList (fun U hu => hhigh U (Finset.mem_toList.mp hu)))
      hr (high_samples.trans inter_subset_right) hD
    have hT : (Y : Set B.X) ⊆ closure (isolatedHigh (B := B) H Y) :=
      hE.trans (closure_mono (inter_subset_inter_left _ high_samples))
    obtain ⟨x, hx⟩ := sample hT
    obtain ⟨hp, he⟩ := isolated_full_period hx.2
    have hc : HighCase (B := B) H :=
      ⟨(first_size hx.1.1).1, (first_size hx.1.1).2, first_profile hx.1.1 hf, fun U hu => (hl U hu).mp hh⟩
    apply (h B d z H Y (by omega) hy hf ha hr he).1 hc _ hT
    exact ⟨O, ho, hne, fun _ ht he => ⟨high_samples (drop_event ht he).1, (drop_event ht he).2⟩⟩
  have low_samples : D ⊆ isolatedLow (B := B) H Y := by
    intro x hx
    obtain ⟨hxo, hm⟩ := point_event hx
    have he := hm.2.resolve_left (fun h => hh h.1)
    refine ⟨(drop_event hxo he).2, ?_⟩
    intro J hj
    have hi := (hO x hxo).2 J hj
    have hle : (sum J.toList).V.data.e Y ≤ (sum J.toList).V.data.e (point x) :=
      le_of_not_gt fun ht => hi ⟨hm.1, .inr ht⟩
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim, B.point_dim] at hle
    unfold score loss
    omega
  have hT := hD.trans (closure_mono low_samples)
  obtain ⟨x, hx⟩ := sample hT
  obtain ⟨hp, he⟩ := isolated_full_period hx.1
  obtain ⟨hsize, hexc, _⟩ := isolated_low_size hf hr hy hx
  obtain ⟨P, _, _⟩ := CodimensionTest.affine_piece B Y
  obtain ⟨t, ht⟩ := (dense_preimage_piece P (fun _ ht => ht.1.1) hT).nonempty
  have hc := secondLevelSize_of_piece P t hf ha hr hy ht
  have hL : LowCase (B := B) z d H :=
    ⟨hsize, hexc, fun U hu => not_not.mp fun h => hh ((hl U hu).mpr h)⟩
  apply (h B d z H Y (by omega) hy hf ha hr he).2 ⟨hL, hc⟩ _ hT
  exact ⟨O, ho, hne, fun _ ht he => low_samples (drop_event ht he).1⟩

end
end ZilberPink.Coordinates.OrbitLoss.OpenIsolatedNondensity

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical IrreducibleFactors WeightedVariation OpenIsolatedNondensity
noncomputable section
variable {B : ModelObj} {z : B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

private theorem exclude_events (h : OpenIsolatedNondensity) (high : Prop) (n : ℕ) :
    ∀ (H : Finset W) (Y : Subvariety B.X), (sdim Y).toNat + H.card = n →
      (∀ U ∈ H, NeatFactor (B := B) z U) → Additive (B := B) H →
      (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E →
      (∀ U ∈ H, high ↔ ¬ LevelAtMostTwo (B := B) U.V) →
      ¬ (Y : Set B.X) ⊆ closure (locus (OpenIsolatedNondensity.events (B := B) high H Y)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H Y he hf ha hr hl
    apply OpenIsolatedNondensity.step h hf ha hr hl
    · intro Z hz heq
      have := sdim_strictMono B.smooth.1 hz
      have hi : 0 ≤ sdim Z := Int.natCast_nonneg _
      exact ih _ (by omega) H Z rfl hf ha (heq.trans hr) hl
    intro K hk
    have := Finset.card_lt_card hk
    exact ih _ (by omega) K Y rfl (fun U hu => hf U (hk.1 hu))
      (fun L hL => ha L (hL.trans hk.1)) (rank_eq_subset hr hk.1) (fun U hu => hl U (hk.1 hu))

/-- It suffices to test lists for which isolation and minimality
hold for every strict point defect drop on a relative open subset. -/
theorem conjecture_iff_open_isolated : BKU.Conjecture ↔ OpenIsolatedNondensity := by
  rw [conjecture_iff_isolated_nondensity]
  constructor
  · intro h B d z H Y hd he hf ha hr hp
    obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
    exact ⟨fun hc _ => hi hc, fun hc _ => hl hc⟩
  intro h B d z H Y _ _ hf ha hr _
  have aux (high : Prop) (hl : ∀ U ∈ H, high ↔ ¬ LevelAtMostTwo (B := B) U.V) :
      ¬ (Y : Set B.X) ⊆ closure ((sum H.toList).V.maximalDropsIn Y) := by
    intro hd
    apply exclude_events h high _ H Y rfl hf ha hr hl
    refine hd.trans (closure_mono ?_)
    intro x hx
    exact mem_iUnion₂.mpr ⟨point x, ⟨singleton_subset_iff.mpr hx.1, .inr hx.2.1⟩, rfl⟩
  constructor
  · intro hc ht
    exact aux True (fun U hu => iff_true_intro (hc.2.2.2 U hu) |>.symm)
      (ht.trans (closure_mono inter_subset_right))
  intro hc ht
  exact aux False (fun U hu => ⟨False.elim, fun hn => hn (hc.1.2.2 U hu)⟩)
    (ht.trans (closure_mono fun _ hx => hx.1))

end
end ZilberPink.Coordinates.OrbitLoss
