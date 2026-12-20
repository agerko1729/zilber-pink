import ZilberPink.ConjugateMovingHorizontal
import ZilberPink.ArithmeticRetractMoving

/-!
# Ordinary returns on endomorphism connections
-/

namespace ZilberPink.Fuchsian.Retract

open Matrix Filter Coordinates EndHodge Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} {Ω : Set ℂ} {x : Ω} {L : Mat r} {A : ℂ → Mat r}

theorem conjugate_ad (σ : ArithmeticAut) (A : ℂ → Mat r) : conjugate σ (ad ∘ A) = ad ∘ conjugate σ A := by
  funext z
  change (ad (A (σ.symm z))).map σ.toRingHom = ad ((A (σ.symm z)).map σ.toRingHom)
  have hi : (1 : Mat r).map σ.toRingHom = 1 := map_one σ.toRingHom.mapMatrix
  unfold ad
  rw [Matrix.map_sub _ σ.toRingHom.map_sub,pair_map,pair_map,hi]

theorem returns_ad (ha : AnalyticOnNhd ℂ A Ω) (hb : AnalyticOnNhd ℂ (ad ∘ A) Ω)
    (γ : Path x x) (hL : L.det ≠ 0) :
    returnMatrix (ad ∘ A) γ (action L) = action (returnMatrix A γ L) := by
  obtain ⟨u,hu,h₀,_⟩ := (linearTable ha).transport.continuation γ L
  have hd := hu.linear_det ha (h₀.symm ▸ hL)
  have he : Along (LinearAt (ad ∘ A)) γ (action ∘ u) := by
    intro t
    obtain ⟨U,hU,ht⟩ := hu t
    have hm : (U (γ t).val).det ≠ 0 := by rw [← ht.self_of_nhds];exact hd t
    have hn := (continuous_id.matrix_det.continuousAt.comp hU.self_of_nhds.continuousAt).eventually_ne hm
    refine ⟨action ∘ U,?_,ht.mono fun _ h => congrArg action h⟩
    filter_upwards [hU,hn] with z hz hn
    exact adjoint_equation hz hn
  rw [returnMatrix_eq (fun t => hb _ (γ t).property) he (congrArg action h₀),
    returnMatrix_eq (fun t => ha _ (γ t).property) hu h₀,action_mul,action_inv hL]
  rfl

theorem acts_of_intertwining (E : IntegralEmbedding (r*r) s) {T : Mat r} {U : Mat s}
    (hd : T.det ≠ 0) (h : action T * E.A = E.A * U) : E.Acts T U := by
  intro v
  change T * unpack (E.A.mulVec v) = unpack (E.A.mulVec (U.mulVec v)) * T
  rw [mulVec_mulVec,← h,← mulVec_mulVec,action,unpack_mulVec,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one]

end
end ZilberPink.Fuchsian.Retract
