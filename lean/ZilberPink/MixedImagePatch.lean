import ZilberPink.ProperImageGerms

/-!
# Analytic charts with compact parameter sets and a possibly varying generic rank
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

structure ImagePatch (n : ℕ) where
  rank : ℕ
  F : AnalyticImageMap n rank
  K : Set (Vec F.d)
  compact : IsCompact K
  subset : K ⊆ F.U
  full : ∀ t ∈ F.U, ∃ᶠ u in 𝓝 t, finrank ℂ (fderiv ℂ F.f u).toLinearMap.range = rank

namespace ImagePatch

variable (P : ImagePatch n)

def region := P.F.f '' P.F.U
def core := P.F.f '' P.K

theorem core_subset : P.core ⊆ P.region := image_mono P.subset
theorem compact_core : IsCompact P.core :=
  P.compact.image_of_continuousOn (P.F.analytic.continuousOn.mono P.subset)

def asRank (h : P.rank = k) : AnalyticImageMap n k where
  d := P.F.d
  f := P.F.f
  U := P.F.U
  isOpen := P.F.isOpen
  analytic := P.F.analytic
  rank_le t ht := (P.F.rank_le t ht).trans h.le

def restrict (U K : Set (Vec P.F.d)) (ho : IsOpen U) (h : U ⊆ P.F.U)
    (hc : IsCompact K) (hs : K ⊆ U) : ImagePatch n where
  rank := P.rank
  F := ⟨P.F.d,P.F.f,U,ho,P.F.analytic.mono h,fun t ht => P.F.rank_le t (h ht)⟩
  K := K
  compact := hc
  subset := hs
  full t ht := P.full t (h ht)

end ImagePatch
end
end ZilberPink.Coordinates
