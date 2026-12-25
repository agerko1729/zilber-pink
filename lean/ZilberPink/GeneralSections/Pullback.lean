import ZilberPink.FrozenOneSquare
import ZilberPink.GeneralSections.Dimension
import ZilberPink.GeneralSections.Pairs
import ZilberPink.Geometric.PeriodZero
import ZilberPink.Geometric.Spread

/-!
# Optimal finiteness under pullback from a section
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ} {C : Subvariety B.X}
local notation "E" => whole B.X

theorem finite_of_range {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    {r : ℕ} {V : Variation B.M r} (hr : range f ⊆ (C : Set B.X))
    (h : ∀ Y ≤ C, (optima V.data.e (inside (Y : Set B.X))).Finite) :
    (V.pullback hf).FiniteOptima := by
  letI := B.M.noetherian
  have hY (Y : Subvariety B.X) :
      {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Z ≤ C}.Finite := by
    have hc := Y.isClosed.inter C.isClosed
    refine ((finite_maximalMembers_inside hc).biUnion (fun T ht => h T (ht.1.trans inter_subset_right))).subset ?_
    rintro Z ⟨hZ, hzc⟩
    obtain ⟨T, ht, hzt⟩ := exists_maximal_inside hc (show Z ∈ inside _ from subset_inter hZ.1 hzc)
    exact mem_iUnion₂.mpr ⟨T, ht, optimal_restrict hZ hzt (ht.1.trans inter_subset_left)⟩
  intro D hD
  exact (V.finite_selected_pullback hf (· ≤ C) hY hD).subset
    (fun Z hZ => ⟨hZ, closure_minimal ((image_subset_range _ _).trans hr) C.isClosed⟩)

/-- Finiteness inside every irreducible closed input in `C`,
stable under adjoining any stationary summand of the same weight. -/
def FiniteOn (W : WeightedVariation B.M w) (C : Subvariety B.X) : Prop :=
  ∀ (Y : Subvariety B.X), Y ≤ C → ∀ T : WeightedVariation B.M w, T.V.data.p E = 0 →
    (optima (W.plus T).V.data.e (inside (Y : Set B.X))).Finite

namespace FiniteOn

variable {W : WeightedVariation B.M w}

/-- A regular image in a closed set lies in one irreducible component. -/
theorem of_components {s : Set B.X} (hs : IsClosed s)
    (h : ∀ Z ∈ maximalMembers (inside s), FiniteOn (B := B) W Z)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (hr : range f ⊆ s) :
    ∃ Z : Subvariety B.X, FiniteOn (B := B) W Z ∧ range f ⊆ (Z : Set B.X) := by
  letI := B.M.noetherian
  have hi : hf.imageClosure (whole A.X) ∈ inside s :=
    closure_minimal ((image_subset_range ..).trans hr) hs
  obtain ⟨Z, hZ, hl⟩ := exists_maximal_inside hs hi
  refine ⟨Z, h Z hZ, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hl (subset_closure ⟨x, mem_univ x, rfl⟩)

variable (hs : FiniteOn (B := B) W C)
include hs

/-- The closed input need not be irreducible. -/
theorem closed {S : Set B.X} (hS : IsClosed S) (hC : S ⊆ (C : Set B.X))
    (T : WeightedVariation B.M w) (ht : T.V.data.p E = 0) :
    (optima (W.plus T).V.data.e (inside S)).Finite := by
  letI := B.M.noetherian
  refine ((finite_maximalMembers_inside hS).biUnion (fun Y hY => hs Y (hY.1.trans hC) T ht)).subset ?_
  intro Z hZ
  obtain ⟨Y, hY, hle⟩ := exists_maximal_inside hS hZ.1
  exact mem_iUnion₂.mpr ⟨Y, hY, optimal_restrict hZ hle hY.1⟩

theorem frozen (u : B.X) (Y : Subvariety B.X) (hY : Y ≤ C) :
    (optima (W.V.frozenPair u).data.e (inside (Y : Set B.X))).Finite := by
  let T := W.freeze u
  have he : (W.V.frozenPair u).data.e = (W.plus T).V.data.e := by
    funext Z
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
    exact congrArg (· - sdim Z) (W.V.directSum_rank_comm T.V (T.weight.trans W.weight.symm) Z)
  rw [he]
  exact hs Y hY T (ShortPower.period_freeze (A := B) W u E)

open ConjugateCount RankSections in
open private singleton_inj from ZilberPink.GlobalCounts.Criterion in
/-- For each positive-dimensional input and anchor the bound can be constant. The
field parameters can include equations of the finite set of optimal points. -/
theorem estimates (u : B.X) {Y : Subvariety B.X} (hY : Y ≤ C) (hd : 0 < sdim Y) :
    ConjugateDrop (W.V.frozenPair u) Y ∧ DegreeEstimate (W.V.frozenPair u) Y := by
  let V := W.V.frozenPair u
  have hf : (optimalPoints V Y).Finite := (hs.frozen u Y hY).preimage singleton_inj.injOn
  obtain ⟨F, hF⟩ := B.parameters_closed hf.isClosed
  obtain ⟨N, hN⟩ := (hf.image fun x => RationalAdvance.lieDenominator V (point x)).bddAbove
  refine ⟨⟨F, fun σ hσ t ht x hx _ => ?_⟩, fun _ => ⟨N, 0, fun x hx _ _ _ => ?_⟩⟩
  · have hy : t x ∈ optimalPoints V Y := (hF σ hσ t ht).le (mem_image_of_mem _ hx)
    have hn : point (t x) ≠ Y := ne_of_apply_ne sdim (by rw [B.point_dim]; exact hd.ne)
    exact hy.2 Y Subset.rfl (lt_of_le_of_ne hy.1 hn)
  simpa only [pow_zero, mul_one] using hN (mem_image_of_mem _ hx)

variable {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (hr : range f ⊆ (C : Set B.X))
include hf hr

theorem pair_pullback (u : A.X) : ((W.V.pullback hf).frozenPair u).FiniteOptima := by
  change ((W.V.frozenPair (f u)).pullback hf).FiniteOptima
  exact finite_of_range hf hr (hs.frozen (f u))

/-- The source may have arbitrary dimension. -/
theorem pullback : (W.V.pullback hf).FiniteOptima := by
  let U := WeightedVariation.pullback hf W
  let u := Classical.arbitrary A.X
  exact (MovingField.right (U.freeze u) U).finiteOptima A.smooth (hs.pair_pullback hf hr u)

private theorem represented_pair {v : ℤ} {U : WeightedVariation A.M v}
    (h : (W.V.pullback hf).LocalHodgeRepresentation U.V) (x : A.X) :
    (U.V.frozenPair x).FiniteOptima := by
  let T := WeightedVariation.pullback hf W
  have ht : (FrozenOne.pair T x).V.LocalHodgeRepresentation (FrozenOne.pair U x).V :=
    representation_plus (representation_freeze (U := T) (U':=U) h x) h
  exact ht.finiteOptima A.smooth (hs.pair_pullback hf hr x)

/-- A stationary summand on the source need not descend to the section. -/
theorem with_fixed {v : ℤ} {U T : WeightedVariation A.M v}
    (h : (W.V.pullback hf).LocalHodgeRepresentation U.V) (ht : T.V.data.p (whole A.X) = 0) :
    (U.plus T).V.FiniteOptima :=
  FrozenOne.finiteOptima U T ht (hs.represented_pair hf hr h)

variable {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)
    (hD : (W.V.pullback hf).LocalHodgeRepresentation D.moving.variation)
include D hD

theorem represented_pullback : V.FiniteOptima :=
  FrozenOne.moving_finiteOptima V.asWeighted D (hs.represented_pair hf hr (U := D.moving.weighted) hD)

/-- This includes the singular-image condition on the actual period image. -/
theorem maximal_atypical {x : A.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup x ≤ Γ)
    (hl : V.DomainLevel A.smooth x Γ) (hp : IsProperMap (V.hodgePeriodMap hg A.smooth)) :
    (maximalMembers (BKU.atypical V hg)).Finite :=
  Variation.FiniteOptima.maximal_atypical (hs.represented_pullback hf hr D hD) hg hl hp

end FiniteOn
end
end ZilberPink.Coordinates.FrozenOne

/-!
## Finiteness over a curve section

An irreducible regular image lies in one component of the section.
Finiteness there with arbitrary fixed summands gives all the single
frozen comparisons on the source, even for a map with large fibers.
-/

namespace ZilberPink.Coordinates.LinearDegree

open Set WeightedVariation RankSections ConjugateCount
noncomputable section

/-- Optimal finiteness on every component, stable under adjoining
same-weight systems of period dimension zero. -/
def FiniteSection {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (s : Set B.X) : Prop :=
  CurveSection B s ∧ ∀ C ∈ maximalMembers (inside s), ∀ A : WeightedVariation B.M w,
    A.V.data.p (whole B.X) = 0 → (optima (W.plus A).V.data.e (inside (C : Set B.X))).Finite

namespace FiniteSection

variable {A B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w} {s : Set B.X}
    (hs : FiniteSection (B := B) W s)
include hs

/-- On a curve the proper subvarieties have dimension zero. -/
theorem component {C : Subvariety B.X} (hC : C ∈ maximalMembers (inside s)) :
    FrozenOne.FiniteOn (B := B) W C := by
  intro Y hY T ht
  rcases hY.eq_or_lt with rfl | hlt
  · exact hs.2 _ hC T ht
  exact Legendre.DisjointCusp.finite_of_dim_lt_one (W.plus T).V
    ((sdim_strictMono B.smooth.1 hlt).trans_eq (hs.1.2.2 C hC))

/-- The anchor need not belong to the section. -/
theorem frozen {C : Subvariety B.X} (hC : C ∈ maximalMembers (inside s)) (u : B.X) :
    (optima (W.V.frozenPair u).data.e (inside (C : Set B.X))).Finite :=
  (hs.component hC).frozen u C le_rfl

theorem estimates {C : Subvariety B.X} (hC : C ∈ maximalMembers (inside s)) (u : B.X) :
    ConjugateDrop (W.V.frozenPair u) C ∧ DegreeEstimate (W.V.frozenPair u) C :=
  (hs.component hC).estimates u le_rfl (by rw [hs.1.2.2 C hC]; exact zero_lt_one)

variable {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (hr : range f ⊆ s)
include hf hr

private theorem range_component :
    ∃ C : Subvariety B.X, FrozenOne.FiniteOn (B := B) W C ∧ range f ⊆ (C : Set B.X) :=
  FrozenOne.FiniteOn.of_components hs.1.1 (fun _ hC => hs.component hC) hf hr

theorem pair_pullback (u : A.X) : ((W.V.pullback hf).frozenPair u).FiniteOptima :=
  (hs.range_component hf hr).elim fun _ h => h.1.pair_pullback hf h.2 u

theorem pullback : (W.V.pullback hf).FiniteOptima :=
  (hs.range_component hf hr).elim fun _ h => h.1.pullback hf h.2

theorem with_fixed {v : ℤ} {U T : WeightedVariation A.M v}
    (h : (W.V.pullback hf).LocalHodgeRepresentation U.V) (ht : T.V.data.p (whole A.X) = 0) :
    (U.plus T).V.FiniteOptima :=
  (hs.range_component hf hr).elim fun _ hC => hC.1.with_fixed hf hC.2 h ht

variable {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)
    (hD : (W.V.pullback hf).LocalHodgeRepresentation D.moving.variation)
include D hD

theorem represented_pullback : V.FiniteOptima :=
  (hs.range_component hf hr).elim fun _ hC => hC.1.represented_pullback hf hC.2 D hD

theorem maximal_atypical {x : A.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup x ≤ Γ)
    (hl : V.DomainLevel A.smooth x Γ) (hp : IsProperMap (V.hodgePeriodMap hg A.smooth)) :
    (maximalMembers (BKU.atypical V hg)).Finite :=
  (hs.range_component hf hr).elim fun _ hC => hC.1.maximal_atypical hf hC.2 D hD hg hl hp

end FiniteSection
end
end ZilberPink.Coordinates.LinearDegree
