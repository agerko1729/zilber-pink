import ZilberPink.SpinPermuteArithmetic
import ZilberPink.SpinArithPullback
import ZilberPink.RationalPowerTraces

/-!
# Arithmetic special subvarieties in arbitrary codimension for permuted rational ternary ideals
-/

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
