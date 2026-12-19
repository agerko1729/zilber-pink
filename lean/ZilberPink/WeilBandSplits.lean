import ZilberPink.WeilBandMaps
import ZilberPink.MovingTestSemicontinuity

/-! # Splitting the filtration of the nilpotent orbit -/

namespace ZilberPink.Coordinates.WeilBand

open Matrix SplitLimit Module WeightEstimate

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B C L T : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem comap_step (hb : B.det ≠ 0) (hc : C.det ≠ 0) (hl : L.det ≠ 0) (p : ℤ)
    (h : stepSpace a C p ≤ (stepSpace a B p).comap L.mulVecLin) :
    stepSpace a C p = (stepSpace a B p).comap L.mulVecLin := by
  have ht : stepSpace a (L*C) p ≤ stepSpace a B p := by
    intro v hv
    change v ∈ step a (L*C) p at hv
    rw [step,columnSpace_mul] at hv
    obtain ⟨x,hx,rfl⟩ := hv
    exact h hx
  have he := Submodule.eq_of_le_of_finrank_eq ht (finrank_step_eq a p (by rw [det_mul];exact mul_ne_zero hl hc) hb)
  refine le_antisymm h fun x hx => ?_
  change L.mulVec x ∈ stepSpace a B p at hx
  rw [← he] at hx
  change L.mulVec x ∈ step a (L*C) p at hx
  rw [step,columnSpace_mul] at hx
  obtain ⟨u,hu,he⟩ := hx
  have hh := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hl)) he
  exact hh ▸ hu

structure Splits (w : ℤ) (a : Fin r → ℤ) (C A : Mat r) : Prop where
  det : A.det ≠ 0
  steps : ∀ p, step a A p = step a C p
  conjugate : ∀ p v, v ∈ piece a A p → star v ∈ step a C (w-p)

theorem Triangles.splits (h : Triangles a B L T) (hB : Polarized w a Q B) (hc : C.det ≠ 0) (hl : L.det ≠ 0)
    (ht : T.det ≠ 0) (e : RationalChange r)
    (hf : ∀ p, stepSpace a C p ≤ (stepSpace a B p).comap (L*e.l).mulVecLin) :
    Splits w a C (e.v*T*B) := by
  have he : e.l.det ≠ 0 ∧ e.v.det ≠ 0 := by
    apply mul_ne_zero_iff.mp
    rw [← det_mul,e.lv,det_one];exact one_ne_zero
  have hm (p) := comap_step hB.basis hc (show (L*e.l).det ≠ 0 by rw [det_mul];exact mul_ne_zero hl he.1) p (hf p)
  let A := e.v*T*B
  have ha : A.det ≠ 0 := by rw [show A = _ from rfl,det_mul,det_mul];exact mul_ne_zero (mul_ne_zero he.2 ht) hB.basis
  refine ⟨ha,fun p => ?_,fun p v hv => ?_⟩
  · have hh : stepSpace a A p ≤ stepSpace a C p := by
      rw [hm]
      intro u hu
      change u ∈ step a (e.v*T*B) p at hu
      rw [step,columnSpace_mul] at hu
      obtain ⟨v,hv,rfl⟩ := hu
      change (L*e.l).mulVec ((e.v*T).mulVec v) ∈ step a B p
      rw [mulVec_mulVec,mul_assoc,← mul_assoc e.l,e.lv,one_mul]
      exact (h.maps hB p).1 hv
    exact congrArg (fun S : Submodule ℂ (Vec r) => (S:Set (Vec r))) (Submodule.eq_of_le_of_finrank_eq hh (finrank_step_eq a p ha hc))
  change star v ∈ stepSpace a C (w-p)
  rw [hm]
  rw [piece,columnSpace_mul] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  change (L*e.l).mulVec (star ((e.v*T).mulVec u)) ∈ step a B _
  rw [← mulVec_mulVec _ e.v,← bar_action e.v,bar_right,mulVec_mulVec,mul_assoc,e.lv,mul_one]
  exact (h.maps hB p).2 u hu

end ZilberPink.Coordinates.WeilBand
