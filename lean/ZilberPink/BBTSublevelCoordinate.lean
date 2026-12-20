import ZilberPink.BBTModularCoordinate

/-!
# Modular projection at a subgroup of the canonical level
-/

namespace ZilberPink.Legendre.Parameter

open Coordinates WeightedVariation DomainQuotient Set Function
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A : Parameter M)

variable [IrreducibleSpace X] {U : WeightedVariation M 1}
    (F : U.MarkedProjection A.weighted) (hs : M.Smooth) (z : X)
    {Γ : Subgroup (RationalChange U.r)}

include F in
theorem exists_sublevel_coordinate (hg : U.V.monodromyGroup z ≤ Γ)
    (hsub : Γ ≤ U.V.monodromyGroup z ⊔ U.V.integralDomainGroup hs z) (hdm : U.V.PreservesDomain z Γ) :
    ∃ G : DomainQuotient Γ (U.V.hodgeDomain z) → ℂ, Continuous G ∧
      (∀ u, Holomorphic univ u G) ∧ ∀ x, G (U.V.hodgePeriodMap hg hs (M.point x)) = jInvariant (A.f x) := by
  let V := U.V
  have hp := V.isQuotientMap_hodgeDomain hs hdm
  have hΓ : Γ ≤ F.projectable Modular.level := hsub.trans (F.projectable_sup hs z (fun _ hi hq => ⟨hi,hq⟩))
  have hd (C : V.hodgeDomain z) : ∃ B, Modular.Displays F.P V.label C.val.val B := by
    obtain ⟨B,hB⟩ := F.projected_lift hs C
    exact ⟨B.val,hB 1⟩
  obtain ⟨G,hc,hg,he⟩ := Modular.exists_projection_coordinate F.P hp hΓ hd
  refine ⟨G,hc,hg,fun x => ?_⟩
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let C : V.hodgeDomain z := ⟨_,V.transportedFrame_mem_hodgeDomain hs γ⟩
  let B : A.variation.hodgeDomain z := ⟨_,A.variation.transportedFrame_mem_hodgeDomain hs γ⟩
  have h : Modular.Displays F.P V.label C.val.val B.val := by
    have h := F.project_mul (F.respects_transport γ) (F.projects x) 1
    rw [F.l_transport] at h
    exact h
  exact (he C).trans (h.projectedJ.trans (A.frameJ_transport γ))

end
end ZilberPink.Legendre.Parameter
