import ZilberPink.PointBounds.Certificates
import ZilberPink.OrbitLoss.Conjecture
import ZilberPink.Isolation.Slices

/-!
# Slicing excessive orbit losses at unchanged generic rank
-/

/-!
## Excessive orbit losses at isolated points

Isolation is relative to an irreducible input. It excludes a
positive dimensional subvariety through the point whose own
orbit loss exceeds its codimension in the input.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set RationalAdvance
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (Y : Subvariety B.X)

variable {V Y} {x : B.X}

theorem isolated_full_period (hx : x ∈ V.maximalDropsIn Y) :
    0 < sdim Y ∧ V.data.p Y = sdim Y := by
  have ho := V.maximalDropsIn_optimal hx
  have hg := CodimensionTest.orbit_growth_source (Y := Y) ho Subset.rfl
  have hf := CodimensionTest.relative_fiber V ho.1 hg
  rw [B.point_dim, V.period_point] at hf
  have hp := V.period_le_sdim Y
  have he := hx.2.1
  have ht := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (show point x ≤ Y from ho.1)
    (fun h => he.ne (congrArg V.data.e h)))
  rw [B.point_dim] at ht
  omega

variable (V Y)

theorem finite_isolated_iff_denominator {T : Set B.X} (h : T ⊆ V.maximalDropsIn Y) :
    T.Finite ↔ ∃ N, ∀ x ∈ T, lieDenominator V (point x) ≤ N := by
  constructor
  · intro hf
    obtain ⟨N, hN⟩ := (hf.image (fun x => lieDenominator V (point x))).bddAbove
    exact ⟨N, fun x hx => hN ⟨x, hx, rfl⟩⟩
  rintro ⟨N, hN⟩
  have hi : Function.Injective (fun x : B.X => point x) := fun _ _ he =>
    singleton_injective (congrArg (fun Z : Subvariety B.X => (Z : Set B.X)) he)
  exact ((finite_optima_denominator V Y.isClosed N).preimage hi.injOn).subset
    fun x hx => ⟨V.maximalDropsIn_optimal (h hx), hN x hx⟩

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Reduction to isolated excessive losses at full generic orbit dimension
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set TopologicalSpace
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- Only test inputs preserving the generic orbit dimension of Y. -/
theorem boundsDrops_of_isolated (Y : Subvariety B.X)
    (h : ∀ Z ≤ Y, V.data.a Z = V.data.a Y →
      ¬ (Z : Set B.X) ⊆ closure (V.maximalDropsIn Z)) : V.BoundsDrops (B := B) Y := by
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) := StrictMono.wellFoundedLT
    (f := fun Z : Subvariety B.X => (⟨Z, Z.isClosed⟩ : Closeds B.X)) (fun _ _ hz => hz)
  have wf : WellFounded ((· < ·) : Subvariety B.X → Subvariety B.X → Prop) := wellFounded_lt
  induction Y using wf.induction with
  | h Y ih =>
    let F := {W : Subvariety B.X | W ≤ Y ∧ 0 < sdim W ∧ V.data.e W < V.data.e Y}
    have hf : ¬ (Y : Set B.X) ⊆ closure (locus F) := by
      intro hd
      obtain ⟨C, hc, ha, ht⟩ := exists_dense_slice V (fun _ hw => ⟨hw.1, hw.2.1⟩) hd
      obtain ⟨D, hD, hn, he⟩ := ih C hc (fun Z hz hZ => h Z (hz.trans hc.le) (hZ.trans ha))
      apply hn.not_ge
      apply ht.trans
      refine closure_minimal ?_ hD
      rintro x ⟨_, W, hW, T, htc, htw, hx, hdim⟩
      apply he T htc _ hx
      have hd' := sdim_strictMono B.smooth.1 hc
      have hl := V.domain_mono htw
      have hw := hW.2.2
      simp only [Variation.source_defect_sdim] at hw ⊢
      omega
    let I := V.maximalDropsIn Y
    obtain ⟨x, hx, hp, hq⟩ := Y.isIrreducible.2 _ _ isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl (not_subset.mp hf) (not_subset.mp (h _ le_rfl rfl))
    let D := (Y : Set B.X) ∩ (closure (locus F) ∪ closure I)
    have hn : ¬ (Y : Set B.X) ⊆ D := fun hi => (hi hx).2.elim hp hq
    refine ⟨D, Y.isClosed.inter (isClosed_closure.union isClosed_closure),
      lt_iff_le_not_ge.mpr ⟨inter_subset_left, hn⟩, ?_⟩
    intro Z hZ he y hy
    refine ⟨hZ hy, ?_⟩
    by_cases ht : y ∈ locus F
    · exact .inl (subset_closure ht)
    have hi (W : Subvariety B.X) (hw : W ≤ Y) (hy' : y ∈ (W : Set B.X))
        (he' : V.data.e W < V.data.e Y) : W = point y := by
      by_contra hne
      have hb := sdim_strictMono B.smooth.1
        (lt_of_le_of_ne (show point y ≤ W from singleton_subset_iff.mpr hy') (Ne.symm hne))
      rw [B.point_dim] at hb
      exact ht (mem_iUnion₂.mpr ⟨W, ⟨hw, hb, he'⟩, hy'⟩)
    rw [hi Z hZ hy he] at he
    exact .inr (subset_closure ⟨hZ hy, he, hi⟩)

end
end ZilberPink.Coordinates.OrbitLoss
