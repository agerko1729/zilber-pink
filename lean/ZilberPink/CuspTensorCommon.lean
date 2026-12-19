import ZilberPink.CuspTensorTransport
import ZilberPink.CuspTensorCriterion
import ZilberPink.CuspTensorMetric

/-! # Equality of face weights passes to every tensor variation -/

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Matrix JointCusp Twist

variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Vec k × Vec d → X} (P : V.PowerCusp f)

theorem common_iff : P.Common ↔ EqualHeightBound V.weight V.label (V.Q P.center) P.H := by
  constructor
  · rintro ⟨D,hD⟩
    exact P.pencils.equalHeightBound P.logs hD
  intro h
  obtain ⟨D⟩ := WeightEstimate.exists_chains (P.logs.rational_ray 1) (nilpotent_generator P.logs.commute P.logs.nilp _)
  exact ⟨D,(P.pencils.commonWeights_iff P.logs D).mpr h⟩

theorem common_tensor (hk : 0 < k) (hc : P.Common) (p q : ℕ) :
    ∃ R : (V.tensorVariation p q).PowerCusp f, R.Common := by
  obtain ⟨R,l,hl,he,_,hH⟩ := P.exists_tensor hk p q
  obtain ⟨b,L,hb,hL,h⟩ := P.common_iff.mp hc
  refine ⟨R,R.common_iff.mpr ?_⟩
  rw [he,hH]
  refine ⟨b,2^(size r p q V.weight) * (max 1 L)^(p*q),hb,by positivity,fun t z u hz hu v _ => ?_⟩
  have hz' := hz.scale hb.le hl
  have hu' := hu.scale hb.le hl
  exact compare_sq p q (P.pencils.marked _ (hu'.at_zero hb)).1 (P.pencils.marked _ (hz'.at_zero hb)).1
    (h _ _ _ hz' hu') v

end ZilberPink.Coordinates.Variation.PowerCusp
