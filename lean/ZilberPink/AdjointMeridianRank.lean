import ZilberPink.AdjointMeridianLimits
import ZilberPink.ScottValues
import ZilberPink.ScottOrdinary

/-! Under arbitrary dyadic coefficient embeddings the moved rank does not increase on substituted inertia. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open AffineLine Trace RiemannCover RiemannCover.Inertia
variable {P : Finset ℂ} {x : Space P} (V : Variation (model P) r)
    {b : Place} {u d : (model P).Loops x}

theorem rank_of_meridian (f : ℚ_[2] →+* ℂ) (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) (g : RiemannCover.galoisGroup (planePoint x))
    (ha : Meridian b (planeLoops x u)) (hd : Meridian (b.conjugate (extension g).val) (planeLoops x d)) :
    ((V.dyadicPi x (AffineLine.galoisAction hP hx g (eta _ u))).map f - 1).rank ≤ (V.piMatrices ((model P).point x) d - 1).rank := by
  have he (u : (model P).Loops x) : planeEquiv x (eta _ u) = eta _ (planeLoops x u) :=
    completedMap_eta _ _
  let ρ := (V.dyadicPi x).comp (planeEquiv x).symm.toMonoidHom
  have hc : Continuous ρ := (dyadic_continuous _).comp (planeEquiv_symm_continuous x)
  have ht (t) : ρ (planeEquiv x t) = V.dyadicPi x t := by
    change V.dyadicPi x ((planeEquiv x).symm (planeEquiv x t)) = _
    rw [MulEquiv.symm_apply_apply]
  have h := mem_closure_conjugates (extension g) ha hd 1 one_ne_zero
  rw [← he,← he] at h
  change RiemannCover.galoisAction hP hx g (planeEquiv x (eta _ u)) ∈ _ at h
  rw [← galoisAction_plane] at h
  have hu : planeEquiv x (AffineLine.galoisAction hP hx g (eta _ u)) ∈
      closure {u | ∃ (k : ℕ) (v : Completed (planePoint x)), u = v * planeEquiv x (eta _ d)^k * v⁻¹} := by
    refine closure_mono ?_ h
    rintro _ ⟨k,v,_,rfl⟩
    exact ⟨k,v,rfl⟩
  have H := rank_of_closure f ρ hc hu
  simpa only [ht,V.map_dyadicPi_eta] using H

end
end ZilberPink.GroupRigidity
