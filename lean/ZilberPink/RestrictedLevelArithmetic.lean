import ZilberPink.RestrictedLevelIdentity
import ZilberPink.RestrictedLevelDomain

/-! Commensurability with the full integral generic group. -/

namespace ZilberPink.Coordinates.Variation

open DomainQuotient
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X)

def integralIdentityGroup : Subgroup (RationalChange r) :=
  (V.rational_genericGroup hs z).integralIdentityPoints

theorem integralIdentityGroup_index :
    (V.integralIdentityGroup hs z).relIndex (V.integralGenericGroup hs z) ≠ 0 :=
  (V.rational_genericGroup hs z).integralIdentityPoints_index

theorem integralIdentityGroup_le_domain : V.integralIdentityGroup hs z ≤ V.integralDomainGroup hs z := by
  let hG := V.rational_genericGroup hs z
  refine le_inf hG.integralIdentityPoints_le (V.preservesDomain_iff.mp ?_)
  intro e he B hB
  have hD := frames_genericDomain (V.polarized z z (V.covers z)) (V.genericGroup_le_similitudeGroup hs z)
  change frames (V.hodgeDomain z) = _ at hD
  rw [hD] at hB ⊢
  exact hG.mem_real_orbit_trans ⟨by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hB.1,
    e.l,he.2,fun _ => rfl⟩ hB

theorem integralDomainGroup_index :
    (V.integralDomainGroup hs z).relIndex (V.integralGenericGroup hs z) ≠ 0 :=
  mt (Subgroup.relIndex_eq_zero_of_le_left (V.integralIdentityGroup_le_domain hs z))
    (V.integralIdentityGroup_index hs z)

theorem arithmeticLevel_iff_commensurable (Γ : Subgroup (RationalChange r)) :
    V.ArithmeticLevel hs z Γ ↔ V.PreservesDomain z Γ ∧ Subgroup.Commensurable (V.integralGenericGroup hs z) Γ := by
  constructor
  · intro h
    refine ⟨h.1,?_,Subgroup.relIndex_ne_zero_trans h.2.2 (V.integralDomainGroup_index hs z)⟩
    exact mt (Subgroup.relIndex_eq_zero_of_le_left inf_le_left) h.2.1
  exact fun h => V.arithmeticLevel_of_commensurable hs z h.1 h.2

/-- Integral generic points in the real identity component and at level l. -/
def connectedPrincipalGroup (l : ℕ) : Subgroup (RationalChange r) :=
  RationalChange.principalGroup (V.integralIdentityGroup hs z) (fun _ he => he.1) l

variable (l : ℕ)

theorem mem_connectedPrincipalGroup (e : RationalChange r) :
    e ∈ V.connectedPrincipalGroup hs z l ↔ e.integral ∧ e.l ∈ realIdentityGroup (V.genericGroup z) ∧ e.Principal l := by
  rw [connectedPrincipalGroup,RationalChange.mem_principalGroup]
  exact and_assoc

theorem connectedPrincipalGroup_le_identity :
    V.connectedPrincipalGroup hs z l ≤ V.integralIdentityGroup hs z := RationalChange.principalGroup_le _ _ _

theorem connectedPrincipalGroup_index [NeZero l] :
    (V.connectedPrincipalGroup hs z l).relIndex (V.integralGenericGroup hs z) ≠ 0 :=
  Subgroup.relIndex_ne_zero_trans (RationalChange.principalGroup_index _ _ l).1.ne' (V.integralIdentityGroup_index hs z)

theorem arithmeticLevel_of_connected {Γ : Subgroup (RationalChange r)}
    (h : Γ ≤ V.integralIdentityGroup hs z) (hf : Γ.relIndex (V.integralGenericGroup hs z) ≠ 0) :
    V.ArithmeticLevel hs z Γ := by
  have hi := h.trans (V.integralIdentityGroup_le_domain hs z)
  apply V.arithmeticLevel_of_commensurable hs z (V.preservesDomain_iff.mpr (hi.trans inf_le_right))
  refine ⟨?_,hf⟩
  rw [Subgroup.relIndex_eq_one.mpr (hi.trans inf_le_left)]
  exact one_ne_zero

theorem arithmeticLevel_connectedPrincipal [NeZero l] :
    V.ArithmeticLevel hs z (V.connectedPrincipalGroup hs z l) :=
  V.arithmeticLevel_of_connected hs z (V.connectedPrincipalGroup_le_identity hs z l)
    (V.connectedPrincipalGroup_index hs z l)
end
end ZilberPink.Coordinates.Variation
