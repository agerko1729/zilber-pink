import ZilberPink.BKUJointStationary
import ZilberPink.MatchElliptic
import ZilberPink.MatchGenerated
import ZilberPink.ModelConjugation.Criterion
import ZilberPink.MovingPeriods.Elliptic
import ZilberPink.MovingPeriods.Ideals
import ZilberPink.RationalCurves.Ideals
import ZilberPink.TernaryHeight.Generic

/-!
# Period curves and small rational monodromy ideals

Unipotent generators rule out the invisible ideals. Every rational
ideal of filtered rank at most one then has dimension at most three.
After restriction to punctured rational lines this gives full
optimal finiteness, with arbitrary fixed part.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set AffineLine DomainQuotient Fuchsian.SpinSquare.Dimension
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

theorem SmallIdeals.ternary_of_unipotent (h : SmallIdeals (B := B) V z) (hu : V.UnipotentGenerators z)
    (D : V.MonodromySplit B.smooth z) : TernaryIdeals (A:=B) D :=
  h.ternary D (fun _ hj => hj.finrank_le_three (fun hle hi hn => hu.neutral_ideal (B:=B) hle hi hn))

theorem SmallIdeals.finite_line {P : Finset ℂ} {W : Variation (model P) r} {x : Space P}
    (h : SmallIdeals (B := LineProduct.base P) W x) (hu : W.UnipotentGenerators x) :
    W.FiniteOptima := by
  let A := LineProduct.base P
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth (smooth P) x
  have ht := h.ternary_of_unipotent hu D
  exact (W.pullbackZilberPink_iff (A:=A)).mp
    (ht.pullback_of_line (hu.moving D) (model P).regular_id Function.surjective_id)

/-- The original base need not be unirational. -/
theorem SmallIdeals.on_lines (h : SmallIdeals (B := B) V z)
    (hm : V.UnipotentGenerators z ∨ NeatLevel (V.monodromyGroup z)) :
    Variation.FiniteOnLines (S := B) V := by
  rcases hm with hu | hn
  · obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
    exact (h.ternary_of_unipotent hu D).on_lines (.inl (hu.moving D))
  intro P f hf
  let x := Classical.arbitrary (Space P)
  exact (h.pullback (A:=LineProduct.base P) hf x).finite_line
    (unipotentGenerators_of_neat _ _ (hn.pullback hf x))

/-- One noncontracted rational curve suffices even if the generic
fiber dimension is positive. -/
theorem SmallIdeals.of_period_line (h : SmallIdeals (B := B) V z)
    (hm : V.UnipotentGenerators z ∨ NeatLevel (V.monodromyGroup z))
    (hp : V.data.p (whole B.X) = 1) {P : Finset ℂ} {f : Space P → B.X}
    (hf : (model P).RegularInCharts B.M f) (hn : (V.pullback hf).data.p (whole (Space P)) ≠ 0) :
    V.FiniteOptima :=
  (V.finiteOptima_iff_nonconstant_one B.smooth hp hf hn (smooth P)).mpr (h.on_lines hm P f hf)

theorem SmallIdeals.unirational (h : SmallIdeals (B := B) V z)
    (hm : V.UnipotentGenerators z ∨ NeatLevel (V.monodromyGroup z))
    (hp : V.data.p (whole B.X) ≤ 1) {d : ℕ} {p : PrimeChart.Pol d} {he : p ≠ 0}
    {f : (AffinePrincipal.obj p he).X → B.X}
    (hf : (AffinePrincipal.obj p he).M.RegularInCharts B.M f) (hs : DenseRange f) :
    V.FiniteOptima :=
  V.pullbackZilberPink_iff.mp (V.finite_of_period_lines hf hs hp (fun _ _ hg _ => h.on_lines hm _ _ hg))

end
end ZilberPink.Coordinates.ModelConjugation

/-! ## At a connected neat level on a punctured line -/

namespace ZilberPink.Coordinates.ModelConjugation

theorem SmallIdeals.of_no_large {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
    (h : ¬ LargeIdeal (B := B) V z) : SmallIdeals (B := B) V z := by
  refine SmallIdeals.of_simple V z fun J hr hs hi hn ha => ?_
  by_contra he
  exact h ⟨J,hr,hs,hi,hn,ha,by omega⟩

end ZilberPink.Coordinates.ModelConjugation

namespace ZilberPink.Coordinates.BKU
open Set AffineLine DomainQuotient ModelConjugation
noncomputable section

theorem neat_line_small_ideals {P : Finset ℂ} {r : ℕ}
    (D : StalkVariation (model P) r) (z : Space P)
    (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hi : Γ ≤ D.atlas.integralIdentityGroup (smooth P) z)
    (hf : Γ.relIndex (D.atlas.integralGenericGroup (smooth P) z) ≠ 0) (hn : NeatLevel Γ)
    (hp : IsProperMap (D.atlas.hodgePeriodMap hg (smooth P)))
    (h : ¬ LargeIdeal (B:=LineProduct.base P) D.atlas z) :
    (maximalMembers (atypical D.atlas hg)).Finite ∧ ZilberPink.locus (atypical D.atlas hg) ≠ univ := by
  have hu := unipotentGenerators_of_neat _ z (hn.mono hg)
  obtain ⟨T⟩ := D.atlas.exists_monodromySplit_smooth (smooth P) z
  exact neat_ternary_ideals D z Γ hg hi hf hn hp T ((SmallIdeals.of_no_large h).ternary_of_unipotent hu T)

end
end ZilberPink.Coordinates.BKU

/-!
## Moving ternary summands and the stationary contribution

Separate the stationary summands without changing the rank on any input.
The stationary summand can have arbitrary rank or nonarithmetic periods.
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Coordinates SpinSweep WeightedVariation
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

theorem separate_ternary {K : List W}
    (hK : ∀ T ∈ K, 0 < T.V.data.p E → SplitTernary (S := B) T)
    (hr : Preserves (B := B) V.asWeighted (sum K)) :
    ∃ (L : List W) (C : W), (∀ T ∈ L, SplitTernary (S := B) T ∧ 0 < T.V.data.p E) ∧
      C.V.data.p E = 0 ∧ Preserves (B := B) V.asWeighted ((sum L).plus C) := by
  let L := K.filter (fun T => T.V.data.p E ≠ 0)
  let S := JointCentralizer.stationary (B := B) E K
  refine ⟨L,sum S,?_,JointCentralizer.stationary_period (B := B) E K,?_⟩
  · intro T hT
    obtain ⟨ht,hp⟩ := List.mem_filter.mp hT
    have hv : 0 < T.V.data.p E :=
      lt_of_le_of_ne (Int.natCast_nonneg _) (of_decide_eq_true hp).symm
    exact ⟨hK T ht hv,hv⟩
  have he (T : W) : T ∈ K ↔ T ∈ L ++ S := by
    by_cases hp : T.V.data.p E = 0 <;> simp [L,S,JointCentralizer.stationary,hp]
  rw [←sum_append]
  apply hr.trans
  exact Preserves.of_both
    (representation_sum _ (fun T hT => (quotient_of_mem ((he T).mpr hT)).representation))
    (representation_sum _ (fun T hT => (quotient_of_mem ((he T).mp hT)).representation))

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Elliptic comparisons for small monodromy ideals

A split polarization on each moving block suffices. Unipotent
generation supplies the splitting under the ideal rank test.
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Coordinates WeightedVariation Legendre.Factors
open private isotropic_of_splitForm from ZilberPink.TernaryHeight.Generic
noncomputable section
variable {B : ModelObj} {U : WeightedVariation B.M 0} {r : ℕ} {V : Variation B.M r}

theorem SplitTernary.splitFiber (h : SplitTernary (S := B) U) (hp : 0 < U.V.data.p (whole B.X))
    (x : B.X) : Dimension.SplitFiber (A := B) U x := by
  obtain ⟨V,hw,rfl,z,D,hi⟩ := h
  let e := D.marking x
  have hb := D.polarized_marking (V.mem_connectedPatch x)
  rw [hw] at hb
  let F : Dimension.Frame := ⟨_,_,_,hb,shape_of_adjacent hb (V.adjacent_of_positive_period hp)⟩
  have hm := e.torusMatch_mul 0 V.label (V.polarized x x (V.covers x)).basis
  refine ⟨1,fun _ => F,fun _ => MTQuotient.ofChange e,⟨fun _ => hm,fun _ => hm.inv,?_⟩,
    fun _ => isotropic_of_splitForm hi⟩
  rw [Fin.sum_univ_one]
  exact e.vl

theorem matched_of_ternary_list {K : List (WeightedVariation B.M 0)}
    (hK : ∀ T ∈ K, 0 < T.V.data.p (whole B.X) → SplitTernary (S:=B) T)
    (hr : SpinSweep.Preserves (B:=B) V.asWeighted (sum K)) :
    ShortPower.MovingMatch (A:=B) (B:=Legendre.Factors.line) V endStandard := by
  obtain ⟨L,C,hL,hC,h⟩ := separate_ternary (V:=V) hK hr
  have hm := matches_endStandard (A:=B) (V:=sum L) fun x =>
    (Dimension.SplitFiber.sum L (fun T ht => (hL T ht).1.splitFiber (hL T ht).2 x)).elliptic
  let z := Classical.arbitrary B.X
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  exact ⟨z,D,ShortPower.MovingMatch.of_split h hC hm (.refl _) D⟩

end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Coordinates.ModelConjugation
open Fuchsian.SpinSquare Legendre.Factors
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

theorem SmallIdeals.matched (h : SmallIdeals (B:=B) V z) (hu : V.UnipotentGenerators z) :
    ShortPower.MovingMatch (A:=B) (B:=Legendre.Factors.line) V endStandard := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  obtain ⟨L,hL,hV⟩ := (h.ternary_of_unipotent hu D).split_with_fixed (W:=V.asWeighted) (hu.moving D)
  exact matched_of_ternary_list hL hV

theorem SmallIdeals.criterion (h : SmallIdeals (B:=B) V z) (hu : V.UnipotentGenerators z) :
    V.FiniteOptima ↔ ∀ Y : Subvariety B.X, 0 < sdim Y → V.data.p Y = sdim Y →
      sdim Y + 2 ≤ V.restrictedMonodromyRank Y → V.InteriorEstimate Y :=
  (h.matched hu).criterion

end
end ZilberPink.Coordinates.ModelConjugation
