import ZilberPink.SpinDimensionPullback
import ZilberPink.SpinArithSpecial
import ZilberPink.QuadraticSliceMonodromy
import ZilberPink.AAJRank

/-!
# Arithmeticity on punctured lines carrying all the monodromy of a ternary family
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
