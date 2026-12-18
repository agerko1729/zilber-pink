import ZilberPink.GraphFiniteness
import ZilberPink.HeightPartial
import ZilberPink.ProjectiveDimension

/-!
# Consequences of the finite-precision graph hypothesis

At the maximum of the two costs, the two subpower bounds cannot
hold simultaneously once the scale is at least two. Thus for a
growing sequence the implication about basis cost already rules
out subpower growth of the initial cost relative to this scale.
Quantifying over all such sequences gives a uniform polynomial
bound for the auxiliary cost at sufficiently large initial cost
on subvarieties passing the component test.
-/

namespace ZilberPink

open Filter

theorem subpower_imp_iff_not_subpower {l : Filter ℕ} [l.NeBot] {b h : ℕ → ℕ}
    (hb : ∀ i, i + 2 ≤ b i) :
    let u := fun i => max (b i) (h i)
    (Subpower l b u → Subpower l h u) ↔ ¬ Subpower l b u := by
  intro u
  constructor
  · intro he hs
    have hm : Subpower l u u := hs.max (he hs)
    obtain ⟨i, hi⟩ := (hm 2).exists
    have hu : 2 ≤ u i := ((Nat.le_add_left 2 i).trans (hb i)).trans (le_max_left _ _)
    have hh := Nat.mul_le_mul_right (u i) hu
    rw [pow_two] at hi
    omega
  · exact fun hn hs => (hn hs).elim

theorem eventually_lt_of_subpower_cost {α : Type*} [PartialOrder α] {L : Ultrafilter ℕ}
    {Z Y : ℕ → α} {B : α → ℕ} {u : ℕ → ℕ} (hle : ∀ᶠ i in (L : Filter ℕ), Z i ≤ Y i)
    (hZ : ¬ Subpower L (B ∘ Z) u) (hY : Subpower L (B ∘ Y) u) :
    ∀ᶠ i in (L : Filter ℕ), Z i < Y i := by
  have hn : ∀ᶠ i in (L : Filter ℕ), Z i ≠ Y i := by
    apply Ultrafilter.eventually_not.mpr
    intro he
    apply hZ
    intro k
    filter_upwards [he, hY k] with i hi hki
    simpa only [Function.comp_apply, hi] using hki
  exact (hle.and hn).mono fun _ h => lt_of_le_of_ne h.1 h.2

namespace Coordinates.Variation.GraphEstimates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {h : M.StableOverAlgebraics}
    {A : Set X} {B H : Subvariety X → ℕ}

/-- The abstract basis cost satisfies a polynomial bound uniform
over the arithmetic subvarieties passing the component test. No identification
of this cost with sizes of actual Hodge bases is assumed. -/
theorem basisCost_polynomial (e : V.GraphEstimates h A B H) :
    ∃ N : ℕ, ∀ Z ∈ inside A, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.PassesComponentTest A Z → N + 2 ≤ B Z → H Z ≤ B Z ^ N := by
  by_contra! hn
  choose Z hA hd ht hb hh using hn
  obtain ⟨L, _, _, hl, _, _, _, _, hc⟩ := e.precision Z (fun i => ⟨hA i, hd i⟩) ht hb
  apply (subpower_imp_iff_not_subpower (b := B ∘ Z) (h := H ∘ Z) hb).mp hc
  intro k
  filter_upwards [(eventually_ge_atTop k).filter_mono hl] with i hi
  have hp : 0 < B (Z i) := by have := hb i; omega
  exact ((Nat.pow_le_pow_right hp hi).trans (hh i).le).trans (le_max_right _ _)

/-- For a growing arithmetic sequence passing the component test, the same
ultrafilter and comparison data give strict enlargement and the
rank inequality. No optimality assumption is needed. -/
theorem strict_enlargement (e : V.GraphEstimates h A B H) (Z : ℕ → Subvariety X)
    (hZ : ∀ i, Z i ∈ inside A ∧ Chow.DefinedOverAlgebraics M.chow (Z i : Set X))
    (ht : ∀ i, V.PassesComponentTest A (Z i)) (hb : ∀ i, i + 2 ≤ B (Z i)) :
    ∃ (L : Ultrafilter ℕ) (g : ℝ) (Y : ℕ → Subvariety X),
      let u := fun i => max (B (Z i)) (H (Z i))
      (L : Filter ℕ) ≤ atTop ∧ 0 ≤ g ∧
      (∀ᶠ i in (L : Filter ℕ), Y i ∈ inside A ∧ Z i < Y i ∧
        Chow.DefinedOverAlgebraics M.chow (Y i : Set X) ∧ RankEstimate V.data.a sdim (Z i) (Y i)) ∧
      Nonempty (V.PrecisionInput L u g Z Y) ∧ Subpower L (B ∘ Y) u ∧ ¬ Subpower L (B ∘ Z) u := by
  obtain ⟨L, g, Y, hl, hg, hy, ⟨q⟩, hc, hh⟩ := e.precision Z hZ ht hb
  let u := fun i => max (B (Z i)) (H (Z i))
  have hz : ¬ Subpower L (B ∘ Z) u :=
    (subpower_imp_iff_not_subpower (b := B ∘ Z) (h := H ∘ Z) hb).mp hh
  have hlt := eventually_lt_of_subpower_cost (hy.mono fun _ h => h.2.1) hz hc
  have hu : Tendsto u (L : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [(eventually_ge_atTop t).filter_mono hl] with i hi
    exact (hi.trans ((Nat.le_add_right i 2).trans (hb i))).trans (le_max_left _ _)
  refine ⟨L, g, Y, hl, hg, ?_, ⟨q⟩, hc, hz⟩
  filter_upwards [hy, hlt, q.comparison ⟨hg, hu⟩] with i hi hstrict hq
  obtain ⟨c⟩ := hq
  exact ⟨hi.1, hstrict, hi.2.2, ComparisonGerm.rank V c (M.height_lt_top (whole X))⟩

end Coordinates.Variation.GraphEstimates
end ZilberPink
