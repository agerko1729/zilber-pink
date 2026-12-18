import ZilberPink.ProjectiveDensity
import ZilberPink.OrdinaryComparison

/-!
# Replacing nearby complex points by nearby algebraic points (§8.1)

Suppose the points approach a limit and a desired condition
holds locally on an arithmetic locus through each point.
The loci may vary. Classical density turns this into an
ordinary sequence of algebraic points with the condition.
We use this for a Lie bound in a fixed marking.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {I : Type*} {l : Filter I} [l.NeBot]

theorem ProjectiveModel.StableOverAlgebraics.exists_seq_of_near
    (h : M.StableOverAlgebraics) {t : I → X} {x : X} {j : Fin n} {P : X → Prop}
    (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (hy : ∀ᶠ i in l, M.rep (t i) j ≠ 0 ∧ ∃ A, Chow.DefinedOverAlgebraics M.chow A ∧
      t i ∈ A ∧ M.Near (t i) (fun y => y ∈ A → P y)) :
    ∃ s : ℕ → X, (∀ i, M.rep (s i) j ≠ 0 ∧ M.AlgebraicPoint (s i) ∧ P (s i)) ∧
      Tendsto (M.chart j ∘ s) atTop (𝓝 (M.chart j x)) := by
  let S := {y | M.rep y j ≠ 0 ∧ M.AlgebraicPoint y ∧ P y}
  have he : ∀ᶠ i in l, M.chart j (t i) ∈ closure (M.chart j '' S) := by
    filter_upwards [hy] with i hi
    obtain ⟨hj, A, hA, ha, hp⟩ := hi
    obtain ⟨U, hU, hu⟩ := hp.in_chart hj
    refine mem_closure_iff_nhds.mpr fun W hW => ?_
    obtain ⟨y, hy, hyj, ⟨hw, hv⟩, hal⟩ := h.exists_algebraicPoint_in_chart hA ha hj (inter_mem hW hU)
    exact ⟨_, hw, y, ⟨hyj, hal, hu y hyj hv hy⟩, rfl⟩
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (isClosed_closure.mem_of_tendsto ht he)
  choose s hs hval using hv
  exact ⟨s, hs, (show M.chart j ∘ s = v from funext hval).symm ▸ ht⟩

namespace Variation.MarkedGraph

variable {r : ℕ} {V : Variation M r} {Y : Subvariety X} (q : V.MarkedGraph Y)

/-- The approximation field of `OrdinaryInput`. The nearby complex
points can be indexed by any nontrivial filter, for example the
ultrafilter used to represent the graph point. -/
theorem exists_approximants (h : M.StableOverAlgebraics) {t : I → X}
    (ht : Tendsto (M.chart q.j ∘ t) l (𝓝 (M.chart q.j (q.base 0))))
    (hy : ∀ᶠ i in l, M.rep (t i) q.j ≠ 0 ∧ ∃ W : Subvariety X,
      W ≤ Y ∧ Chow.DefinedOverAlgebraics M.chow (W : Set X) ∧ t i ∈ (W : Set X) ∧
      ∃ (G : Set (Mat r)) (hG : RationalGroup G),
        lieSpace hG ≤ (tangentMap q.Ψ).range ∧
        M.Near (t i) (fun y => y ∈ (W : Set X) → y ∈ V.patch q.i ∧ V.markedGroup q.i y ⊆ G)) :
    ∃ s : ℕ → X, (∀ᶠ i in atTop, M.rep (s i) q.j ≠ 0) ∧
      Tendsto (M.chart q.j ∘ s) atTop (𝓝 (M.chart q.j (q.base 0))) ∧
      (∀ᶠ i in atTop, M.AlgebraicPoint (s i)) ∧ (∀ᶠ i in atTop, s i ∈ (Y : Set X)) ∧
      ∀ᶠ i in atTop, lie (V.markedGroup q.i (s i)) ⊆ ((tangentMap q.Ψ).range : Set (Mat r)) := by
  let P := fun y => y ∈ (Y : Set X) ∧
    lie (V.markedGroup q.i y) ⊆ ((tangentMap q.Ψ).range : Set (Mat r))
  have hp : ∀ᶠ i in l, M.rep (t i) q.j ≠ 0 ∧ ∃ A, Chow.DefinedOverAlgebraics M.chow A ∧
      t i ∈ A ∧ M.Near (t i) (fun y => y ∈ A → P y) := by
    filter_upwards [hy] with i hi
    obtain ⟨hj, W, hw, hd, hi, G, hG, hl, hm⟩ := hi
    refine ⟨hj, W, hd, hi, hm.mono ?_⟩
    intro y hy hyw
    obtain ⟨hv, hle⟩ := hy hyw
    exact ⟨hw hyw, (lieSpace_mono (V.markedGroup_rational hv) hG hle).trans hl⟩
  obtain ⟨s, hs, hu⟩ := h.exists_seq_of_near ht hp
  exact ⟨s, Eventually.of_forall (fun i => (hs i).1), hu,
    Eventually.of_forall (fun i => (hs i).2.1), Eventually.of_forall (fun i => (hs i).2.2.1),
    Eventually.of_forall (fun i => (hs i).2.2.2)⟩

end Variation.MarkedGraph
end ZilberPink.Coordinates
