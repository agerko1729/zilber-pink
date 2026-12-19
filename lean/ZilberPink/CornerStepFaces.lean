import ZilberPink.CornerStepChange
import ZilberPink.WeilBandLevels
import ZilberPink.MixedCuspSystem

/-! # Hodge ranks on a face agree locally with their ranks at the corner -/

namespace ZilberPink.Coordinates.JointCusp

open WeightEstimate Matrix NormedSpace Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {M B : Mat r} {D : Chains M}

theorem Grading.morphism_face (h : Grading D w a B N) (I : Finset (Fin k)) :
    h.lim.mixed.Morphism h.lim.mixed (face N I).mulVecLin (-2) (-1) :=
  h.lim.morphism (h.logs.rational_ray (faceIndex I) (starRingAut (R := ℂ)))
    (fun _ _ hv => h.lower_weight _ hv) (fun _ _ hv => h.lower_step _ hv)

theorem Grading.reflected_face (h : Grading D w a B N) (I : Finset (Fin k)) (E : Chains (face N I)) :
    E.Reflected a B :=
  ⟨h.lim.det,(h.morphism_face I).jump_shift E⟩

variable (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
include h hn hF

theorem Pencils.face_dims (S : FaceSystem N) :
    ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ I : Finset (Fin k), ∀ m : Fin k → ℕ, (∀ i, i ∈ I ↔ 0 < m i) →
      ∀ z : Vec k, (∀ i, if i ∈ I then 0 ≤ (z i).im else 0 < (z i).im) → freeze I (down z) = x.1 →
      ∀ E : Chains (generator N (index m)), ∀ p j,
        E.stepDim a (action N z * F x) p j = (S.chains I).stepDim a (F 0) p j := by
  obtain ⟨D⟩ := exists_chains (hn.rational_ray 1) (nilpotent_generator hn.commute hn.nilp _)
  have hg := h.grading hn hF (fun _ => zero_lt_one) D
  have hl (I) := hF.analytic.continuousAt.eventually ((hg.reflected_face I (S.chains I)).local_all _)
  filter_upwards [h.face_limit_weighted hn hF,eventually_all.mpr hl] with x hx hl I m hm z hz he E p j
  have hu := (hx I m hm z hz he E).reflected E (hn.rational_ray m (starRingAut (R := ℂ)))
  have hw := h.weighted_level hn hm (S.chains I) E
  have ht := hn.action_level (S.chains I) z
  rw [(S.chains I).dim_change E hw (action_det hn.commute z) ht]
  exact hl I ((S.chains I).reflected_change E hw (action_det hn.commute z) ht hu) p j

end ZilberPink.Coordinates.JointCusp
