import ZilberPink.MatchingLineRestrict
import ZilberPink.ComparisonInverseLie

/-!
# Full monodromy and generic orbit rank under maps surjective on loops
-/

namespace ZilberPink.Coordinates.Variation

open Function Set
variable {A B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
    (hv : V.FullMonodromyLie B.smooth z)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hl : ∀ x : A.X, Surjective (FundamentalGroup.map hf.onPoints (A.M.point x)))

include hv hl

theorem FullMonodromyLie.pullback_of_loops (x : A.X) : (V.pullback hf).FullMonodromyLie A.smooth x := by
  apply ((V.pullback hf).fullMonodromyLie_iff_torus A.smooth x).mpr
  intro y
  change hodgeTorus V.weight V.label (V.H (f y) (f y)) ⊆ matrixClosure ((V.pullback hf).monodromyGroup y)
  rw [V.pullback_monodromyGroup_of_surjective hf y (hl y)]
  exact hv.torus_le_at (f y)

theorem FullMonodromyLie.group_of_loops : (V.pullback hf).data.g (whole A.X) = V.data.g (whole B.X) := by
  let x := Classical.arbitrary A.X
  rw [(hv.pullback_of_loops hf hl x).group_dimension x,hv.group_dimension (f x),
    monodromyDimension,monodromyDimension,V.monodromy_lie_pullback_of_loops hf hl x]

theorem FullMonodromyLie.domain_of_loops : (V.pullback hf).data.a (whole A.X) = V.data.a (whole B.X) := by
  obtain ⟨x,_,hx⟩ := ((V.pullback hf).group_isGreatest (whole A.X)).1
  have he : V.dimPointLie (f x) = V.data.g (whole B.X) := hx.trans (hv.group_of_loops hf hl)
  exact V.domain_pullback_of_max hf (V.orbit_of_max_group_smooth B.smooth (Y := whole B.X) (mem_univ _) he)

end ZilberPink.Coordinates.Variation
