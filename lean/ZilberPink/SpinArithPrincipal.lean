import ZilberPink.SpinPermuteDetect
import ZilberPink.SpinPermuteSurjective
import ZilberPink.SpinPermuteCriterion
import ZilberPink.SpinSliceDrop
import ZilberPink.AffinePrincipalDimension
import ZilberPink.SpinDimensionSplitting
import ZilberPink.SpinSweepRanks
import ZilberPink.SpinDimensionPullback
import ZilberPink.SpinArithSpecial
import ZilberPink.QuadraticSliceMonodromy
import ZilberPink.AAJRank
import ZilberPink.RationalPowerTraces

/-!
# Arithmetic special subvarieties in arbitrary codimension for permuted rational ternary ideals
-/

/-!
## Arithmeticity in arbitrary codimension via lines carrying the full fundamental group
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function Filter Module
open scoped Topology
noncomputable section

variable {d n : ℕ} {p : PrimeChart.Pol d}

variable (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
  {r : ℕ} (V : Variation (obj p hp).M r)
  {Y : Subvariety (obj p hp).X}

include ha

theorem exists_surjective_special_line (hY : Y ∈ V.data.special) (hd : sdim Y + 1 = d)
    {D : Set (obj p hp).X} (hD : IsClosed D) (hn : ¬ (Y : Set (obj p hp).X) ⊆ D) :
    ∃ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X)
      (hf : (AffineLine.model P).RegularInCharts (obj p hp).M f) (u : AffineLine.Space P),
      (∀ t ∈ P, IsAlgebraic ℚ t) ∧
      (∀ t, IsAlgebraic ℚ (AffineLine.coord t) → (obj p hp).M.AlgebraicPoint (f t)) ∧
      (∀ t, Surjective (FundamentalGroup.map hf.onPoints t)) ∧
      point u ∈ (V.pullback hf).data.special ∧ f u ∈ (Y : Set (obj p hp).X) \ D := by
  have hy : Y ≠ whole (obj p hp).X := by
    intro he
    rw [he,dimension] at hd
    omega
  obtain ⟨S,hS,hs,h⟩ := V.exists_closed_of_special_drop (B:=obj p hp) hY hy
  obtain ⟨P,f,hf,b,u,hP,ht,hw,hb,hu⟩ := exists_surjective_line hp ha hd hD hn hS hs
  exact ⟨P,f,hf,u,hP,ht,hw,h P f hf b u hu.1 hb,hu⟩

variable (h : ∀ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X)
      (hf : (AffineLine.model P).RegularInCharts (obj p hp).M f),
      (∀ t ∈ P, IsAlgebraic ℚ t) →
      (∀ t, Surjective (FundamentalGroup.map hf.onPoints t)) →
      ∀ u, point u ∈ (V.pullback hf).data.special → IsAlgebraic ℚ (AffineLine.coord u))

include h

theorem arithmetic_special_divisor_of_loops (hY : Y ∈ V.data.special) (hd : sdim Y + 1 = d) :
    Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X) := by
  let B := obj p hp
  let S := {x ∈ (Y : Set B.X) | B.M.AlgebraicPoint x}
  have he : closure S = (Y : Set B.X) := by
    refine Subset.antisymm (closure_minimal (fun _ hx => hx.1) Y.isClosed) ?_
    by_contra hn
    obtain ⟨P,f,hf,u,hP,ht,hw,hu,hy,hz⟩ := exists_surjective_special_line hp ha V hY hd isClosed_closure hn
    exact hz (subset_closure ⟨hy,ht u (h P f hf hP hw u hu)⟩)
  rw [←he]
  exact (stable p ha hp).closure_defined_of_algebraicPoint (fun _ hx => hx.2)

theorem arithmetic_specials_of_loops
    (hd : ∀ x, ScalarIncidence.DetectsAt (B:=obj p hp) V x) : V.ArithmeticSpecials (B:=obj p hp) :=
  ScalarIncidence.arithmetic_specials hp V (fun _ => arithmetic_special_divisor_of_loops hp ha V h) ha hd

end
end ZilberPink.Coordinates.AffinePrincipal

/-!
## Arithmetic descent by line slices for permuted ternary ideals

Only lines that carry the fundamental group of the base are needed.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Set Function Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {W : Variation A.M r} {x : A.X}

theorem TernaryIdeals.detects {z : A.X} {D : W.MonodromySplit A.smooth z} (h : TernaryIdeals D)
    (y : A.X) : ScalarIncidence.DetectsAt (B:=A) D.moving.variation y := by
  obtain ⟨n,P,hP⟩ := h.local_splittings
  have hd := moving_domain_eq (ι:=Fin n) D (fun x => by
    obtain ⟨F,hF⟩ := hP x
    exact ⟨F x,P,hF.self.1⟩)
  obtain ⟨F,hF⟩ := hP y
  exact detects_of_splittings (A:=A) D.moving.weighted.weight hd hF

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r} {z : (obj p hp).X}
  {D : V.MonodromySplit (obj p hp).smooth z} (h : TernaryIdeals (A:=obj p hp) D)
  (ha : PrimeChart.ArithmeticProjection.Algebraic p)

def LoopPoints (A : ModelObj) (V : Variation A.M r) : Prop :=
  ∀ (P : Finset ℂ) (f : AffineLine.Space P → A.X) (hf : (AffineLine.model P).RegularInCharts A.M f),
    (∀ t ∈ P, IsAlgebraic ℚ t) → (∀ t, Surjective (FundamentalGroup.map hf.onPoints t)) →
    ∀ u, point u ∈ (V.pullback hf).data.special → IsAlgebraic ℚ (AffineLine.coord u)

include h ha

theorem TernaryIdeals.moving_of_loops (hL : LoopPoints (obj p hp) D.moving.variation) :
    D.moving.variation.ArithmeticSpecials (B:=obj p hp) :=
  arithmetic_specials_of_loops hp ha _ hL h.detects

theorem TernaryIdeals.moving_of_source_loops (hL : LoopPoints (obj p hp) V) :
    D.moving.variation.ArithmeticSpecials (B:=obj p hp) := by
  let B := obj p hp
  have he := V.endSubsystem_representation B.smooth z D.moving
  apply ScalarIncidence.arithmetic_specials hp _ _ ha h.detects
  intro Y hY hd
  apply arithmetic_special_divisor_of_loops hp ha V hL _ hd
  intro Z hlt heq
  have hi := he.increment B.smooth hlt.le
  have hl := D.moving.variation.domain_lt_of_special_smooth B.smooth hY hlt
  have hm := V.domain_eq_smooth B.smooth hlt.le heq.symm
  omega

theorem TernaryIdeals.arithmetic_of_loops (hL : LoopPoints (obj p hp) V) (hw : V.weight = 0)
    {u : (obj p hp).X} (hf : V.FullMonodromyLie (obj p hp).smooth u) :
    V.ArithmeticSpecials (B:=obj p hp) := by
  let U : WeightedVariation (obj p hp).M V.weight := ⟨r,V,rfl⟩
  exact (SpinSweep.Preserves.joint (B:=obj p hp) (U:=U) D).full_specials D.zero (.refl V) hw hf
    (h.moving_of_source_loops ha hL)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension

/-!
## Arithmeticity on punctured lines carrying all the monodromy of a ternary family
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open AffineLine
variable {A : ModelObj} {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

variable {s : ℕ} {W : Variation A.M s} {y : A.X} (h : TernaryIdeals D)
    {P : Finset ℂ} {f : Space P → A.X} (hf : (model P).RegularInCharts A.M f)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hl : ∀ t, Surjective (FundamentalGroup.map hf.onPoints t))

include h hp hl

theorem TernaryIdeals.line_represented (hr : V.LocalHodgeRepresentation W)
    (hw : W.weight = 0) (hW : W.FullMonodromyLie A.smooth y) :
    (W.pullback hf).ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨E,hE⟩ := h.exists_line_pullback hf (fun t => hl ((model P).point t)) u
  have hi := hW.pullback_of_loops (A:=ClosedFamily.plane P) hf (fun t => hl ((model P).point t)) u
  exact Permuted.represented_specials E hp hE (hr.pullback hf) hw hi

theorem TernaryIdeals.line_moving (u : Space P) (hu : point u ∈ (D.moving.variation.pullback hf).data.special) :
    IsAlgebraic ℚ (coord u) := by
  have ha := h.line_represented hf hp hl (V.endSubsystem_representation A.smooth z D.moving)
    D.moving.weighted.weight D.fullLie
  exact (singleton_defined_iff (stable_of_algebraic hp) u).mp (ha _ hu)

theorem TernaryIdeals.line_full (hw : V.weight = 0) (hV : V.FullMonodromyLie A.smooth y)
    (u : Space P) (hu : point u ∈ (V.pullback hf).data.special) : IsAlgebraic ℚ (coord u) :=
  (singleton_defined_iff (stable_of_algebraic hp) u).mp (h.line_represented hf hp hl (.refl V) hw hV _ hu)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension

/-! ## Application to permuted ternary ideals -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

section General
variable {A : ModelObj} {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

theorem TernaryIdeals.loopPoints (h : TernaryIdeals D) : LoopPoints A D.moving.variation :=
  fun _ _ hf hp hl u hu => h.line_moving hf hp hl u hu

end General

section Principal

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r} {z : (obj p hp).X}
  {D : V.MonodromySplit (obj p hp).smooth z} (h : TernaryIdeals (A:=obj p hp) D)
  (ha : PrimeChart.ArithmeticProjection.Algebraic p)

include h ha

theorem TernaryIdeals.moving_specials : D.moving.variation.ArithmeticSpecials (B:=obj p hp) :=
  h.moving_of_loops ha h.loopPoints

theorem TernaryIdeals.represented_specials {s : ℕ} {T : Variation (obj p hp).M s} {y : (obj p hp).X}
    (hr : V.LocalHodgeRepresentation T) (hw : T.weight = 0) (hf : T.FullMonodromyLie (obj p hp).smooth y) :
    T.ArithmeticSpecials (B:=obj p hp) := by
  let U : WeightedVariation (obj p hp).M V.weight := ⟨r,V,rfl⟩
  exact (SpinSweep.Preserves.joint (B:=obj p hp) (U:=U) D).full_specials D.zero hr hw hf (h.moving_specials ha)

theorem TernaryIdeals.arithmetic_specials (hf : V.FullMonodromyLie (obj p hp).smooth z) :
    V.ArithmeticSpecials (B:=obj p hp) := by
  let U : WeightedVariation (obj p hp).M V.weight := ⟨r,V,rfl⟩
  have he : SpinSweep.Preserves (B:=obj p hp) U D.moving.weighted :=
    ⟨V.endSubsystem_representation _ z D.moving,congrFun (hf.moving_orbit D).symm⟩
  exact he.specials (h.moving_specials ha)

theorem TernaryIdeals.filling_specials (hf : V.data.a (whole _) ≤ V.data.p (whole _)) :
    V.ArithmeticSpecials (B:=obj p hp) := by
  let U : WeightedVariation (obj p hp).M V.weight := ⟨r,V,rfl⟩
  exact (SpinSweep.Preserves.moving (B:=obj p hp) (U:=U) D hf).specials (h.moving_specials ha)

end Principal

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
