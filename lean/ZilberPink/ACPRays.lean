import ZilberPink.ACPBranch
import ZilberPink.ACPDichotomy
import ZilberPink.ConeHypersurface

/-!
# Finite intersections with lines through an omitted center

The inverse image of the exceptional divisor of the
projection on any such line is finite. The disk test
also applies when the parameter tends to infinity.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {S : Set X}

open CurveProjection.LinePatches

theorem CoverProjection.finite_ray_meromorphic (F : M.CoverProjection d) (hS : M.MeromorphicDiskTest S)
    {x : Vec d} (hx : MvPolynomial.eval x F.p ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, y ∉ F.projection S) (v : Vec d) :
    {t : ℂ | x + t • v ∈ F.projection S}.Finite := by
  classical
  let L := fun t : ℂ => x + t • v
  have ha (z) : AnalyticAt ℂ L z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hh : Tendsto L (𝓝 0) (𝓝 x) := by simpa [L] using (ha 0).continuousAt.tendsto
  apply finite_of_stable ((hh.eventually he).filter_mono nhdsWithin_le_nhds)
  intro i z
  obtain ⟨p,hp⟩ := Cone.line_polynomial F.p x v
  have hn : p ≠ 0 := by
    intro hn
    apply hx
    simpa [hn] using (hp 0).symm
  have hm : MeromorphicAt (coordinate i) z := by
    cases i
    · exact MeromorphicAt.id z
    exact (MeromorphicAt.id z).inv
  have hL : MeromorphicAt (L ∘ coordinate i) z := (MeromorphicAt.const x z).add (hm.smul (MeromorphicAt.const v z))
  apply F.meromorphicDiskTest_projection hS hL
  filter_upwards [coordinate_generic p.roots.toFinset i z] with t ht
  refine ⟨(ha _).comp ht.1,fun h => ht.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr ?_))⟩
  exact (hp _).trans h

theorem CoverProjection.finite_ray (F : M.CoverProjection d) (hS : M.DiskTest S)
    {x : Vec d} (hx : MvPolynomial.eval x F.p ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, y ∉ F.projection S) (v : Vec d) :
    {t : ℂ | x + t • v ∈ F.projection S}.Finite :=
  F.finite_ray_meromorphic hS.meromorphic hx he v

end ZilberPink.Coordinates.ProjectiveModel
