import ZilberPink.CorrespondencePointSpecial
import ZilberPink.CorrespondencePointArithmetic
import ZilberPink.LegendreAutValues

/-!
# Special and optimal subvarieties for arithmetic elliptic pairs
-/

namespace ZilberPink.Legendre

open Set Coordinates
noncomputable section

namespace Parameter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A B : Parameter M) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (ha : ∀ (σ : ArithmeticAut) x, A.f (hM.act σ x) = σ (A.f x))
    (hb : ∀ (σ : ArithmeticAut) x, B.f (hM.act σ x) = σ (B.f x))

include ha hb

theorem pairRank_act (σ : ArithmeticAut) (x : X) :
    (A.variation.directSum B.variation rfl).pointOrbitRank (hM.act σ x) =
      (A.variation.directSum B.variation rfl).pointOrbitRank x := by
  rw [A.pairRank_eq B,A.pairRank_eq B,ha,hb]
  exact pairRank_invariant σ.toRingEquiv (by simp [twice,A.nonzero x,A.ne_one x])
    (by simp [twice,B.nonzero x,B.ne_one x])

include hs

theorem pair_special_defined {Y : Subvariety X} (hy : Y ∈ (A.variation.directSum B.variation rfl).data.special) :
    Chow.DefinedOverAlgebraics M.chow (Y : Set X) :=
  (A.variation.directSum B.variation rfl).special_defined_of_rank_invariant hs hM (A.pairRank_act B hM ha hb) hy

theorem pair_optimum_defined {S : Set X} (hS : Chow.DefinedOverAlgebraics M.chow S)
    {Y : Subvariety X} (hy : Y ∈ optima (A.variation.directSum B.variation rfl).data.e (inside S)) :
    Chow.DefinedOverAlgebraics M.chow (Y : Set X) :=
  (A.variation.directSum B.variation rfl).optimum_defined_of_rank_invariant hs hM (A.pairRank_act B hM ha hb) hS hy

end Parameter

namespace PeriodSquare

theorem pointRank_act (σ : ArithmeticAut) (x : Plane) :
    pair.pointOrbitRank (stable_plane.act σ x) = pair.pointOrbitRank x :=
  A.pairRank_act B stable_plane (fun τ t => congrFun (coords_act τ t) 0) (fun τ t => congrFun (coords_act τ t) 1) σ x

theorem special_defined {Y : Subvariety Plane} (hY : Y ∈ pair.data.special) :
    Chow.DefinedOverAlgebraics M.chow (Y : Set Plane) :=
  pair.special_defined_of_rank_invariant smooth_plane stable_plane pointRank_act hY

theorem optimum_defined {S : Set Plane} (hS : Chow.DefinedOverAlgebraics M.chow S)
    {Y : Subvariety Plane} (hY : Y ∈ optima pair.data.e (inside S)) :
    Chow.DefinedOverAlgebraics M.chow (Y : Set Plane) :=
  pair.optimum_defined_of_rank_invariant smooth_plane stable_plane pointRank_act hS hY

end PeriodSquare
end
end ZilberPink.Legendre
