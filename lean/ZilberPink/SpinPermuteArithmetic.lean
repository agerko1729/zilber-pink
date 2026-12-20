import ZilberPink.SpinPermuteDetect
import ZilberPink.SpinPermuteDivisor
import ZilberPink.SpinDimensionSplitting
import ZilberPink.SpinSweepRanks

/-!
# Arithmetic descent by line slices for permuted ternary ideals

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
