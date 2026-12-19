import ZilberPink.PeriodIdentityDomain

/-!
# Changing the reference point retains the entire singular preimage
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

theorem IdentityTransport.period (h : V.IdentityTransport x z)
    (hf : V.monodromyGroup x ≤ Γ) (hg : V.monodromyGroup z ≤ Γ) :
    V.chosenPeriodMap hf = V.chosenPeriodMap hg := by
  letI := M.pathConnected_points
  obtain ⟨δ,hδ⟩ := h
  funext u
  let γ := PathConnectedSpace.somePath (M.point u) (M.point x)
  rw [V.chosenPeriodMap_eq_class hf γ,V.chosenPeriodMap_eq_class hg (γ.trans δ)]
  apply congrArg
  apply Subtype.ext
  change (V.transportChange γ).l * V.H u u = (V.transportChange (γ.trans δ)).l * V.H u u
  rw [transportChange_trans_mul,hδ,one_mul]

theorem ReferenceLattice.singular_constant (D : V.ReferenceLattice z) (hs : M.Smooth)
    (hf : (D.variation hs).monodromyGroup x ≤ Γ) (hg : (D.variation hs).monodromyGroup z ≤ Γ) :
    (D.variation hs).chosenPeriodMap hf ⁻¹' (D.variation hs).hodgeSingular hf =
      (D.variation hs).chosenPeriodMap hg ⁻¹' (D.variation hs).hodgeSingular hg := by
  let W := D.variation hs
  have hp := (D.identityTransport hs x).period hf hg
  have hh : W.hodgeSingular hf = W.hodgeSingular hg := by
    unfold hodgeSingular
    calc
      _ = W.domainSingular hf (W.hodgeDomain z) := congrArg _ (D.domain_constant hs x)
      _ = _ := by unfold domainSingular domainPeriodImage polarizedPeriodImage; rw [hp]; rfl
  rw [hh,hp]
end
end ZilberPink.Coordinates.Variation
