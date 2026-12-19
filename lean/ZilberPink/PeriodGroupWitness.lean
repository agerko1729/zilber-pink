import ZilberPink.TransportAgreement
import ZilberPink.PeriodExchangeLevel

/-!
# Integral group witnesses attached to individual quotient periods
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open ProjectiveModel
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

def GroupWitness (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (p : FlagQuotient a Γ)
    (R : Matrix (Fin r) (Fin r) ℚ) (G : Set (Mat r)) : Prop :=
  ∃ A : InvertibleFrame r, Polarized w a Q A.val ∧ flagClass a Γ A = p ∧
    GroupAgreement R G Q (pointGroup w a A.val)

theorem GroupWitness.agreement {p : FlagQuotient a Γ}
    {P R : Matrix (Fin r) (Fin r) ℚ} {G H : Set (Mat r)}
    (h₁ : GroupWitness w Q p P G) (h₂ : GroupWitness w Q p R H)
    (hQ : Γ ≤ PeriodSymmetry.isometries Q) (hI : ∀ e ∈ Γ, e.integral) :
    GroupAgreement P G R H := by
  obtain ⟨A,ha,ha',h⟩ := h₁
  obtain ⟨B,hb,hb',h'⟩ := h₂
  obtain ⟨e,he,hh⟩ := (flagClass_eq_iff a Γ A B).mp (ha'.trans hb'.symm)
  exact (h.trans ⟨e,hI e he,hQ he,
    e.pointGroup_eq (e.piece_image_of_step ha hb (fun i => (hh i).symm))⟩).trans h'.symm

theorem Variation.groupWitness [IrreducibleSpace X] (V : Variation M r) {z : X}
    (hΓ : V.monodromyGroup z ≤ Γ) (x : X) :
    GroupWitness V.weight (V.Q z) (V.chosenPeriodMap hΓ x) (V.Q x) (V.markedGroup x x) := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  refine ⟨V.transportedFrame γ,V.polarized_transportedFrame γ,(V.chosenPeriodMap_eq_class hΓ γ).symm,
    V.transportChange γ,V.transportChange_integral γ,V.transportChange_isometry γ,?_⟩
  exact (V.transportChange γ).pointGroup_eq (fun i => (columnSpace_mul ..).symm)

end
end ZilberPink.Coordinates
