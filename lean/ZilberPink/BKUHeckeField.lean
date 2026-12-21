import ZilberPink.LowRank
import ZilberPink.BKUHeckeReturn
import ZilberPink.BKUTorusReturn
import ZilberPink.BKUCutCurveDrop
import ZilberPink.ArithmeticGainDrops

/-!
# Arithmetic special subvarieties when the Hodge domain has dimension at most one
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)

include hb in
/-- On a curve, every drop from orbit dimension one to zero occurs
at an algebraic point, even if the period map ramifies there. -/
theorem algebraic_of_curve_domain_drop (hd : sdim (whole B.X) = 1) (ha : V.data.a (whole B.X) ≤ 1)
    {x : B.X} (hr : V.pointOrbitRank x < V.data.a (whole B.X)) : B.M.AlgebraicPoint x := by
  have hn : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
  obtain ⟨e,he,hfix,hm⟩ := V.exists_rational_return B.smooth (x := x) (by omega) (by omega)
  have hG : V.markedGroup x x ⊆ V.genericGroup x :=
    pointGroup_le _ _ _ (V.rational_genericGroup B.smooth x) (V.torus_subset_genericGroup x)
  exact ReturnLocus.algebraic_of_return V x e hb hd (by omega) (hG he) hfix hm

include hb in
/-- The base can have any dimension. Only its embedded model must
be stable over the algebraic numbers. No arithmetic presentation of
the filtration or the flat connection is required. -/
theorem arithmetic_specials_of_domain_le_one (ha : V.data.a (whole B.X) ≤ 1) :
    V.ArithmeticSpecials := by
  intro Y hY
  by_cases hy : Y = whole B.X
  · subst Y
    exact B.M.definedOverAlgebraics_univ
  have hd : sdim Y + 1 = sdim (whole B.X) := by
    have hl := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Y) hy)
    have hu : sdim (whole B.X) - sdim Y ≤ V.data.a (whole B.X) - V.data.a Y :=
      (V.data_bounds B.smooth).codim_le hY (le_whole Y)
    have hn : 0 ≤ V.data.a Y := Int.natCast_nonneg _
    omega
  refine V.arithmetic_special_divisor_of_curves hb ?_ hY hd
  intro A hA f hf hd' _ _ x _ hr
  have ht : (V.pullback hf).data.a (whole A.X) ≤ 1 := by
    rw [(V.pullback_ranks hf B.smooth _).2]
    exact (V.domain_mono (le_whole _)).trans ha
  exact (hA.singleton_iff_algebraicPoint x).mpr ((V.pullback hf).algebraic_of_curve_domain_drop hA hd' ht hr)

include hb in
/-- In particular this applies to every polarized integral system
of lattice rank at most three on any stable smooth model. -/
theorem arithmetic_specials_of_low_rank (hr : r ≤ 3) : V.ArithmeticSpecials :=
  V.arithmetic_specials_of_domain_le_one hb (V.domain_le_one_low_rank hr _)

end
end ZilberPink.Coordinates.Variation
