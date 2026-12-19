import ZilberPink.FaceGrowthBalance
import ZilberPink.ComparableEndsFlow

/-! # Balance is independent of a change of splitting preserving the weights -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Module Set

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {N M B T : Mat r} (D : Chains N) (E : Chains M)

theorem balancedSteps_change (he : ∀ j, D.level j = E.level j) (hT : T.det ≠ 0)
    (ht : ∀ j, MapsTo T.mulVec (D.level j) (D.level j)) (h : E.BalancedSteps w a (T*B)) :
    D.BalancedSteps w a B := by
  have hd : B.det ≠ 0 := by intro hn; exact h.det (by rw [det_mul,hn,mul_zero])
  have hi : Function.Injective T.mulVecLin := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT))
  let f := LinearEquiv.ofBijective T.mulVecLin ⟨hi, LinearMap.surjective_of_injective hi⟩
  have hL (j) : (D.level j).map f.toLinearMap = E.level j := by
    rw [← he]
    refine Submodule.eq_of_le_of_finrank_le ?_ (f.finrank_map_eq _).ge
    rintro _ ⟨u,hu,rfl⟩
    exact ht _ hu
  have hF (p) : (stepSpace a B p).map f.toLinearMap = stepSpace a (T*B) p := by
    apply SetLike.coe_injective
    change T.mulVec '' step a B p = step a (T*B) p
    exact (columnSpace_mul ..).symm
  have hD (p j) : E.stepDim a (T*B) p j = D.stepDim a B p j := by
    unfold stepDim
    rw [← hF,← hL,← Submodule.map_inf _ f.injective,f.finrank_map_eq]
  have hJ (j) : E.jump ⊤ j = D.jump ⊤ j := by unfold jump; rw [he,he]
  refine ⟨hd,?_⟩
  intro k hk p
  simpa only [hD,hJ] using h.negative_sum hk p

end ZilberPink.Coordinates.WeightEstimate.Chains
