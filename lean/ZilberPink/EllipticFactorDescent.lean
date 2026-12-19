import ZilberPink.EllipticFactorParameters
import ZilberPink.CorrespondencePointSpecial

/-!
# Arithmetic descent for simultaneous elliptic quotients
-/

namespace ZilberPink.Legendre.Factors.Parameters

open Set Coordinates
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {I : Type} [Finite I]
    {V : WeightedVariation M 1} {W : WeightedVariation N 1} {u : X → I → ℂ} {v : T → I → ℂ}
    (P : Parameters V u)
include P

theorem rank_conjugate (Q : Parameters W v) (σ : ℂ ≃+* ℂ) {x : X} {y : T}
    (he : v y = σ ∘ u x) : W.V.pointOrbitRank y = V.V.pointOrbitRank x := by
  rw [P.rank,Q.rank,he,parameterClasses_conjugate _ (P.avoids x)]

variable (hM : M.StableOverAlgebraics)
    (he : ∀ (σ : ArithmeticAut) x, u (hM.act σ x) = σ ∘ u x)
include he

theorem rank_act (σ : ArithmeticAut) (x : X) :
    V.V.pointOrbitRank (hM.act σ x) = V.V.pointOrbitRank x :=
  P.rank_conjugate P σ.toRingEquiv (he σ x)

variable [IrreducibleSpace X] (hs : M.Smooth) {Y : Subvariety X}
include hs

theorem special_defined (hY : Y ∈ V.V.data.special) : Chow.DefinedOverAlgebraics M.chow (Y : Set X) :=
  V.V.special_defined_of_rank_invariant hs hM (P.rank_act hM he) hY

theorem optimum_defined {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hY : Y ∈ optima V.V.data.e (inside A)) : Chow.DefinedOverAlgebraics M.chow (Y : Set X) :=
  V.V.optimum_defined_of_rank_invariant hs hM (P.rank_act hM he) hA hY

end
end ZilberPink.Legendre.Factors.Parameters
