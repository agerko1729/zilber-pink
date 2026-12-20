import ZilberPink.MatchingLieDominant
import ZilberPink.AAGCurveBasepoint
import ZilberPink.NFFinite
import ZilberPink.SmoothOrbit

/-!
# Restriction through a maximal point along a map surjective on loops
-/

namespace ZilberPink.Coordinates.Variation

open Function Set
variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    {x : A.X} (hx : V.pointOrbitRank (f x) = V.data.a (whole B.X))

include hx in
theorem domain_pullback_of_max :
    (V.pullback hf).data.a (whole A.X) = V.data.a (whole B.X) := by
  apply le_antisymm
  · obtain ⟨y,_,hy⟩ := ((V.pullback hf).domain_isGreatest (whole A.X)).1
    rw [← hy]
    exact (V.domain_isGreatest (whole B.X)).2 ⟨f y,mem_univ _,rfl⟩
  rw [← hx]
  exact ((V.pullback hf).domain_isGreatest (whole A.X)).2 ⟨x,mem_univ _,rfl⟩

include hx in
theorem genericGroup_pullback_of_max :
    (V.pullback hf).genericGroup x = V.genericGroup (f x) := by
  let U := V.pullback hf
  have hy : U.pointOrbitRank x = U.data.a (whole A.X) := hx.trans (V.domain_pullback_of_max hf hx).symm
  have hu := U.group_of_max_orbit_smooth A.smooth (Y := whole A.X) (mem_univ _) hy
  have hv := V.group_of_max_orbit_smooth B.smooth (Y := whole B.X) (mem_univ _) hx
  exact (U.genericGroup_eq_of_max A.smooth hu).trans (V.genericGroup_eq_of_max B.smooth hv).symm

variable (hl : ∀ z : A.X, Surjective (FundamentalGroup.map hf.onPoints (A.M.point z)))

include hl in
theorem monodromy_lie_pullback_of_loops (z : A.X) :
    lieSpace ((V.pullback hf).rational_algebraicMonodromy z) = lieSpace (V.rational_algebraicMonodromy (f z)) := by
  apply SetLike.coe_injective
  change lie (matrixClosure ((V.pullback hf).monodromyGroup z)) = lie (matrixClosure (V.monodromyGroup (f z)))
  rw [V.pullback_monodromyGroup_of_surjective hf z (hl z)]

include hx hl in
theorem full_pullback_of_loops_max (hV : V.FullMonodromyLie B.smooth (f x)) :
    (V.pullback hf).FullMonodromyLie A.smooth x := by
  unfold FullMonodromyLie at *
  rw [V.monodromy_lie_pullback_of_loops hf hl x,hV]
  apply SetLike.coe_injective
  change lie (V.genericGroup (f x)) = lie ((V.pullback hf).genericGroup x)
  rw [V.genericGroup_pullback_of_max hf hx]

include hl in
theorem period_one_of_surjective_loops (ha : sdim (whole A.X) = 1) (hp : 0 < V.data.p (whole B.X)) :
    (V.pullback hf).data.p (whole A.X) = 1 := by
  let z := Classical.arbitrary A.X
  have hn : (V.pullback hf).data.p (whole A.X) ≠ 0 := by
    rw [ne_eq,(V.pullback hf).period_zero_iff_finite_monodromy_smooth A.smooth z,
      V.pullback_monodromyGroup_of_surjective hf z (hl z),
      ← V.period_zero_iff_finite_monodromy_smooth B.smooth (f z)]
    exact ne_of_gt hp
  have hu := (V.pullback hf).period_le_sdim (whole A.X)
  have ht : 0 ≤ (V.pullback hf).data.p (whole A.X) := Int.natCast_nonneg _
  omega

end ZilberPink.Coordinates.Variation
