import ZilberPink.Isolation.ExcludedPairs
import ZilberPink.MovingPeriods.Slicing

/-!
# Two generic bounds for periods on a smooth base

The first bound measures contraction. Among the subvarieties T
containing an irreducible input Y, minimize the ambient codimension
of T plus its period dimension. This gives the smallest codimension
of a period-zero member through a general point of Y, even when Y
lies in the exceptional locus of the ambient fiber bound.

The second bound applies when the detecting periods are positive.
Weak density then controls the restricted monodromy rank outside
a closed set containing no input of full orbit dimension.
-/

namespace ZilberPink.Coordinates.Variation
open Set TopologicalSpace
open private OrbitLoss.relative_all from ZilberPink.Isolation.ExcludedPairs
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (Y : Subvariety B.X)
local notation "E" => whole B.X

/-- The minimum is taken over all irreducible inputs containing Y. -/
def periodDepth : ℤ :=
  sInf ((fun T => sdim E - sdim T + V.data.p T) '' Ici Y)

private theorem periodDepth_bdd :
    BddBelow ((fun T => sdim E - sdim T + V.data.p T) '' Ici Y) := by
  refine ⟨V.data.p Y, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  change V.data.p Y ≤ sdim E - sdim T + V.data.p T
  have := (sdim_strictMono B.smooth.1).monotone (le_whole T)
  have := V.period_mono ht
  omega

theorem periodDepth_attained :
    ∃ T, Y ≤ T ∧ V.periodDepth (B := B) Y = sdim E - sdim T + V.data.p T := by
  have hn : ((fun T => sdim E - sdim T + V.data.p T) '' Ici Y).Nonempty := ⟨_, Y, show Y ≤ Y from le_rfl, rfl⟩
  obtain ⟨T, hT, he⟩ := Int.csInf_mem hn (V.periodDepth_bdd Y)
  exact ⟨T, hT, he.symm⟩

theorem periodDepth_le {T : Subvariety B.X} (h : Y ≤ T) :
    V.periodDepth (B := B) Y ≤ sdim E - sdim T + V.data.p T :=
  csInf_le (V.periodDepth_bdd Y) ⟨T, h, rfl⟩

theorem periodDepth_bounds :
    V.data.p Y ≤ V.periodDepth (B := B) Y ∧ V.periodDepth (B := B) Y ≤ V.data.p E := by
  obtain ⟨T, hT, he⟩ := V.periodDepth_attained Y
  have := (sdim_strictMono B.smooth.1).monotone (le_whole T)
  have := V.period_mono hT
  have := V.periodDepth_le Y (le_whole Y)
  omega

theorem periodDepth_eq_iff :
    V.periodDepth (B := B) Y = V.data.p Y ↔ V.data.p Y = V.data.p E := by
  constructor
  · intro h
    obtain ⟨T, hT, he⟩ := V.periodDepth_attained Y
    have hp := V.period_mono hT
    rcases (le_whole T).eq_or_lt with rfl | ht
    · omega
    have := sdim_strictMono B.smooth.1 ht
    omega
  intro h
  have := V.periodDepth_bounds Y
  omega

/-- Even members with positive period satisfy the lower bound after
adding their period dimension to their codimension. -/
theorem open_periodDepth :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, ∀ Z : Subvariety B.X, x ∈ (Z : Set B.X) →
        V.periodDepth (B := B) Y ≤ sdim E - sdim Z + V.data.p Z := by
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) :=
    StrictMono.wellFoundedLT (f := fun T : Subvariety B.X => (⟨T, T.isClosed⟩ : Closeds B.X))
      (fun _ _ h => h)
  let P := fun (T : Subvariety B.X) (x : B.X) => ∀ Z ≤ T, x ∈ (Z : Set B.X) →
    V.periodDepth (B := B) Y ≤ sdim E - sdim Z + V.data.p Z
  have step (T : Subvariety B.X) : ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, P T x := by
    have wf : WellFounded ((· < ·) : Subvariety B.X → Subvariety B.X → Prop) := wellFounded_lt
    induction T using wf.induction with
    | h T ih =>
      by_cases hi : Y ≤ T
      swap
      · exact ⟨(T : Set B.X)ᶜ, T.isClosed.isOpen_compl, not_subset.mp hi,
          fun x hx _ hz hm => (hx.2 (hz hm)).elim⟩
      obtain ⟨G, hg, ⟨t, ht, ht'⟩, hG⟩ := V.exists_relative_open_fiber_bound (B := B) T
      let C := (T : Set B.X) ∩ Gᶜ
      have hc : IsClosed C := T.isClosed.inter hg.isClosed_compl
      have hlt : C ⊂ (T : Set B.X) := lt_iff_le_not_ge.mpr ⟨inter_subset_left, fun h => (h ht).2 ht'⟩
      let F := maximalMembers (inside C)
      letI := (finite_maximalMembers_inside hc).to_subtype
      obtain ⟨O, ho, hn, hO⟩ := OrbitLoss.relative_all fun i : F =>
        ih i.val (show (i.val : Set B.X) ⊂ T from lt_of_le_of_lt i.property.1 hlt)
      refine ⟨O, ho, hn, fun x hx Z hz hm => ?_⟩
      by_cases he : ((Z : Set B.X) ∩ G).Nonempty
      · have := hG Z hz he
        have := V.periodDepth_le Y hi
        omega
      obtain ⟨R, hR, hZR⟩ := exists_maximal_inside hc
        (show Z ∈ inside C from fun y hy => ⟨hz hy, fun h => he ⟨y, hy, h⟩⟩)
      exact hO x hx ⟨R, hR⟩ Z hZR hm
  obtain ⟨O, ho, hn, hO⟩ := step E
  exact ⟨O, ho, hn, fun x hx Z => hO x hx Z (le_whole Z)⟩

theorem generic_contracted_codimension :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, V.PeriodCodimAt (B := B) x (V.periodDepth (B := B) Y) ∧
        ∃ Z : Subvariety B.X, x ∈ (Z : Set B.X) ∧ V.data.p Z = 0 ∧
          sdim E - sdim Z = V.periodDepth (B := B) Y := by
  obtain ⟨O, ho, hn, hO⟩ := V.open_periodDepth Y
  obtain ⟨T, hT, he⟩ := V.periodDepth_attained Y
  refine ⟨O, ho, hn, fun x hx => ?_⟩
  have h : V.PeriodCodimAt (B := B) x (V.periodDepth (B := B) Y) := by
    intro Z hz hp
    have := hO x hx Z hz
    omega
  obtain ⟨Z, hxZ, _, hp, hd⟩ := V.exists_large_flat_extension
    (show point x ≤ T from singleton_subset_iff.mpr (hT hx.1)) (V.period_point x)
  have := h Z (hxZ rfl) hp
  exact ⟨h, Z, hxZ rfl, hp, by omega⟩

end
end ZilberPink.Coordinates.Variation

/-! ## Weak density and restricted monodromy rank -/

namespace ZilberPink.Coordinates
open Set Classical WeightedVariation HorizontalDimension
open private Variation.finite_below_cover from ZilberPink.Geometric.Positive
noncomputable section

variable {B : ModelObj} {r : ℕ} {z : B.X} {V : Variation B.M r}
local notation "E" => whole B.X

/-- A uniform lower bound for the restricted monodromy rank of
members with all detecting periods positive. -/
theorem Variation.DetectsMonodromy.open_positive_rank {P : Subvariety B.X → Prop}
    (h : V.DetectsMonodromy (B := B) z P) (hm : V.OrbitFromMonodromy) :
    ∃ O : Set B.X, IsOpen O ∧
      (∀ Y, V.data.a Y = V.data.a E → ((Y : Set B.X) ∩ O).Nonempty) ∧
      ∀ Z : Subvariety B.X, ((Z : Set B.X) ∩ O).Nonempty → P Z →
        V.data.a E - sdim E ≤ V.restrictedMonodromyRank Z - sdim Z := by
  let b := V.data.a E - sdim E
  let bad := fun Z : Subvariety B.X => P Z ∧ V.restrictedMonodromyRank Z - sdim Z < b
  obtain ⟨F, hF, hl, hc⟩ := Variation.finite_below_cover (A := bad) V E (by
    intro T _ ha
    let D := locus {W | W ≤ T ∧ bad W}
    have ht : closure D ⊆ (T : Set B.X) :=
      closure_minimal (iUnion₂_subset fun W hw => hw.1) T.isClosed
    have hn : ¬ (T : Set B.X) ⊆ closure D := by
      intro hd
      obtain ⟨I, hI, s, L, hL⟩ := h.1
      letI := hI
      have hne : ((T : Set B.X) ∩ univ).Nonempty := by rw [inter_univ]; exact T.isIrreducible.nonempty
      obtain ⟨W, _, _, hr, hp, he⟩ := weak_density V L b isOpen_univ hne (hd.trans (closure_mono (by
        refine iUnion₂_subset fun Z hz t ht => ?_
        exact mem_iUnion₂.mpr ⟨Z, ⟨hz.1, (hL Z).mp hz.2.1, hz.2.2⟩, ht⟩)))
      rw [h.2 W (hr.trans ha) ((hL W).mpr hp), hm.at_point z] at he
      have hw := (sdim_strictMono B.smooth.1).monotone (le_whole W)
      unfold b at he
      omega
    exact ⟨closure D, isClosed_closure, lt_iff_le_not_ge.mpr ⟨ht, hn⟩,
      fun W hw hw' x hx => subset_closure (mem_iUnion₂.mpr ⟨W, ⟨hw, hw'⟩, hx⟩)⟩)
  letI := hF.to_subtype
  let A := fun Z : F => (Z.val : Set B.X)
  have ho : IsClosed (⋃ Z, A Z) := isClosed_iUnion_of_finite fun Z => Z.val.isClosed
  refine ⟨(⋃ Z, A Z)ᶜ, ho.isOpen_compl, ?_, ?_⟩
  · intro Y hY
    apply not_subset.mp
    intro hx
    obtain ⟨Z, hZ⟩ := Cover.one_member Y.isIrreducible _ (fun Z : F => Z.val.isClosed)
      (fun _ ht => mem_iUnion.mp (hx ht))
    exact ((hl Z.property).2.not_ge (hY.symm.le.trans (V.domain_mono hZ)))
  intro Z ⟨x, hx, ho⟩ hp
  by_contra! hn
  obtain ⟨T, hT, hZT⟩ := hc Z (le_whole _) ⟨hp, hn⟩
  exact ho (mem_iUnion.mpr ⟨⟨T, hT⟩, hZT hx⟩)

/-- Equality of orbit and restricted moving ranks passes to represented
systems. Equality of the Lie algebras themselves is unnecessary. -/
theorem OrbitLoss.represented_moving_on {U W : WeightedVariation B.M 0}
    (h : W.V.LocalHodgeRepresentation U.V) {Z : Subvariety B.X}
    (hm : W.V.restrictedMonodromyRank Z = W.V.data.a Z) :
    U.V.restrictedMonodromyRank Z = U.V.data.a Z := by
  let P := AnchorSpread.piece B Z
  let x := Classical.arbitrary P.B.X
  have he (T : WeightedVariation B.M 0) :
      (T.V.pullback P.regular).data.a (whole P.B.X) = T.V.data.a Z := by
    rw [(T.V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole]
  have hf : (W.V.pullback P.regular).OrbitFromMonodromy :=
    ⟨x, by rw [← W.V.restrictedMonodromyRank_eq P.regular P.image_of_whole x, he, hm]⟩
  have hg := SliceGain.represented_moving (B := P.B) (pullback P.regular W) hf
    (pullback P.regular U) (h.pullback P.regular)
  rw [U.V.restrictedMonodromyRank_eq P.regular P.image_of_whole x, ← he]
  exact hg.at_point x

end
end ZilberPink.Coordinates
