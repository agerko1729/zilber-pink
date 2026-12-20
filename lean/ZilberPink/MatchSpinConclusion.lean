import ZilberPink.MatchSpinFiber
import ZilberPink.MatchSpinIdeal
import ZilberPink.RationalPowerTraces

/-!
# Zilber–Pink for small orbit dimension with split ternary monodromy
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open AffineLine
variable {A : ModelObj} {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

variable (h : TernaryIdeals D) (hi : NullIdeals D)
include h hi

theorem TernaryIdeals.splitFiber (x : A.X) : SplitFiber (A:=A) D.moving.weighted x := by
  obtain ⟨n,L,hL,he⟩ := h.projections
  choose J hJ hK using hL
  choose G hG using fun j => local_factor D (J j) h (hJ j) (hK j) x
  refine ⟨n,fun j => G j x,fun j => (L j).proj,
    ⟨fun j => (hG j).self.2.1,fun j => (hG j).self.2.2,he⟩,fun j => ?_⟩
  change Isotropic (G j x).Q
  rw [(hG j).self.1]
  exact hi.isotropic (hJ j) (hK j)

/-- No arithmetic hypothesis on the base or on the parameters. -/
theorem TernaryIdeals.finite_moving_le_six (hn : D.s ≤ 6) :
    D.moving.variation.FiniteOptima := by
  have hd := h.domain_eq
  apply finite_of_split_fibers (h.splitFiber hi)
  change D.moving.variation.data.a (whole A.X) ≤ 2
  omega

theorem TernaryIdeals.finite_full_le_six (hf : V.FullMonodromyLie A.smooth z) (hn : D.s ≤ 6) :
    V.FiniteOptima := by
  have he : D.moving.variation.data.e = V.data.e := by
    funext Y
    exact congrArg (· - sdim Y) (congrFun (hf.moving_orbit D) Y)
  have hv := h.finite_moving_le_six hi hn
  unfold Variation.FiniteOptima at hv ⊢
  rwa [he] at hv

/-- Analytic finiteness at every admissible arithmetic level, including
after any regular pullback to another smooth model. -/
theorem TernaryIdeals.zilberPink_le_six (hf : V.FullMonodromyLie A.smooth z) (hn : D.s ≤ 6) :
    V.PullbackZilberPink (A:=A) :=
  V.pullbackZilberPink_iff.mpr (h.finite_full_le_six hi hf hn)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
