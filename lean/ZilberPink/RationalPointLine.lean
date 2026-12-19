import ZilberPink.RationalPointSystem
import ZilberPink.RationalPointGeneric

/-!
# Every strict point drop on an embedded line gives a maximal atypical singleton
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal AffinePrincipal.Incidence

namespace EmbeddedSystem

variable (E : EmbeddedSystem)

theorem maximal_optimal : E.maximalPoints ⊆ E.optimalPoints := by
  rw [E.maximalPoints_eq]
  rintro x ⟨hd,h⟩
  refine ⟨mem_univ _,fun Z _ hlt => lt_of_not_ge fun he => ?_⟩
  exact hlt.ne' (h Z (hlt.le rfl) (he.trans_lt hd))

theorem maximal_of_one (hd : E.d = 1) {x : E.B.X}
    (h : 2 ≤ E.V.data.a (whole E.B.X) - E.V.pointOrbitRank x) : x ∈ E.maximalPoints := by
  have he : sdim (whole E.B.X) = 1 := (dimension E.p E.hp).trans (by rw [hd]; rfl)
  rw [E.maximalPoints_eq]
  refine ⟨?_,fun Y hx ha => ?_⟩
  · rw [E.V.source_defect_point,Variation.source_defect_sdim,he]
    change E.V.pointOrbitRank x < E.V.data.a (whole E.B.X) - 1
    omega
  have hp : point x ≤ Y := singleton_subset_iff.mpr hx
  by_contra hn
  have hy := sdim_strictMono E.B.smooth.1 (lt_of_le_of_ne hp (Ne.symm hn))
  have hn' : Y ≠ whole E.B.X := fun hh => by rw [hh] at ha; exact lt_irrefl _ ha
  have ht := sdim_strictMono E.B.smooth.1 (lt_of_le_of_ne (le_whole Y) hn')
  rw [E.B.point_dim] at hy
  rw [he] at ht
  omega

end EmbeddedSystem
end
end ZilberPink.Coordinates
