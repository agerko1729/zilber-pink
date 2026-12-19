import ZilberPink.ReflectionLimits
import ZilberPink.ScottValues
import ZilberPink.ScottOrdinary
import ZilberPink.FrickeHodge

/-!
# The reflection identity in the actual substituted monodromy
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Trace RiemannCover RiemannCover.Inertia

variable {P : Finset ℂ} {x : Space P} {r : ℕ} (V : Variation (model P) r)
    {b : Place} {a d : (model P).Loops x}

/-- At one puncture, ordinary local monodromy differs from the identity by rank at most one. -/
def HasReflection (x : Space P) : Prop :=
  ∃ b ∈ puncturePlaces P, ∃ d : (model P).Loops x, Meridian b (planeLoops x d) ∧
    (V.piMatrices ((model P).point x) d - 1).rank ≤ 1

theorem contracts_of_meridian (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) (g : RiemannCover.galoisGroup (planePoint x))
    (ha : Meridian b (planeLoops x a))
    (hd : Meridian (b.conjugate (extension g).val) (planeLoops x d))
    (hr : (V.piMatrices ((model P).point x) d - 1).rank ≤ 1) :
    Reflection.Contracts (V.dyadicPi x (galoisAction hP hx g (eta _ a)) - 1) := by
  have he (u : (model P).Loops x) : planeEquiv x (eta _ u) = eta _ (planeLoops x u) :=
    completedMap_eta _ _
  let ρ := (V.dyadicPi x).comp (planeEquiv x).symm.toMonoidHom
  have hc : Continuous ρ := (dyadic_continuous _).comp (planeEquiv_symm_continuous x)
  have ht (t) : ρ (planeEquiv x t) = V.dyadicPi x t := by
    change V.dyadicPi x ((planeEquiv x).symm (planeEquiv x t)) = _
    rw [MulEquiv.symm_apply_apply]
  have h := mem_closure_conjugates (extension g) ha hd 1 one_ne_zero
  rw [← he,← he] at h
  change RiemannCover.galoisAction hP hx g (planeEquiv x (eta _ a)) ∈ _ at h
  rw [← galoisAction_plane] at h
  have hu : planeEquiv x (galoisAction hP hx g (eta _ a)) ∈
      closure {u | ∃ (k : ℕ) (v : Completed (planePoint x)), u = v * planeEquiv x (eta _ d)^k * v⁻¹} := by
    refine closure_mono ?_ h
    rintro _ ⟨k,v,_,rfl⟩
    exact ⟨k,v,rfl⟩
  have hD : Reflection.Contracts (ρ (planeEquiv x (eta _ d)) - 1) := by
    rw [ht]
    obtain ⟨f⟩ := padic_complex_embedding 2
    apply Reflection.contracts_of_map f
    change Reflection.Contracts (f.mapMatrix (V.dyadicPi x (eta _ d) - 1))
    rw [map_sub,map_one]
    change Reflection.Contracts ((V.dyadicPi x (eta _ d)).map f - 1)
    rw [V.map_dyadicPi_eta]
    exact Reflection.contracts_of_rank hr
  simpa only [ht] using Reflection.contracts_of_closure ρ hc hu hD

end ZilberPink.Coordinates.AffineLine
