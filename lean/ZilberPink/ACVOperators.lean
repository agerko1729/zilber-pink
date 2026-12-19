import ZilberPink.ACVFlag
import ZilberPink.ACVConjugate

/-! # The grading and the nilpotent act on the limiting filtration -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains.LimitFlag

open Matrix HodgeMinors Set

variable {r : ℕ} {N A B : Mat r} {D : Chains N} {a : Fin r → ℤ} (h : D.LimitFlag a A B)
include h

private theorem maps {T : Mat r} {p q : ℤ}
    (ht : ∀ k v, v ∈ step a A p → D.Below k v →
      T.mulVec ((phase N Complex.I).mulVec ((D.project k).mulVec v)) ∈ step a B q) :
    MapsTo T.mulVec (step a B p) (step a B q) := by
  intro b hb
  let u := (phase N Complex.I)⁻¹.mulVec b
  have he : (phase N Complex.I).mulVec u = b := by
    rw [show u = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (phase_det N Complex.I)),one_mulVec]
  rw [← he,← D.project_sum u,mulVec_sum,mulVec_sum]
  apply (stepSpace a B q).sum_mem
  intro k _
  obtain ⟨v,hv,hb,he'⟩ := h.lift p u (he.symm ▸ hb) k
  rw [← he']
  exact ht k v hv hb

theorem preserves (p : ℤ) :
    MapsTo (D.Y + (2*Complex.I) • N).mulVec (step a B p) (step a B p) := by
  refine h.maps fun k v hv hk => ?_
  rw [mulVec_mulVec,D.Y_flow,← mulVec_mulVec,D.Y_project,mulVec_smul]
  exact (stepSpace a B p).smul_mem _ (h.leading _ _ _ hv hk)

theorem lowers (p : ℤ) (ht : MapsTo N.mulVec (step a A p) (step a A (p-1))) :
    MapsTo N.mulVec (step a B p) (step a B (p-1)) := by
  refine h.maps fun k v hv hk => ?_
  have he := D.project_N (k-2)
  rw [sub_add_cancel] at he
  rw [mulVec_mulVec,(phase_comm Complex.I).eq,← mulVec_mulVec,mulVec_mulVec _ N,← he,← mulVec_mulVec]
  exact h.leading (k-2) _ _ (ht hv) (D.N_below hk)

end ZilberPink.Coordinates.WeightEstimate.Chains.LimitFlag
