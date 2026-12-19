import ZilberPink.BranchConjugate

/-! # Testing all stabilizer elements when the cardinality is exact -/

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Set Filter JointCusp BranchProbe PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k d c r p : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Space k d → X} (P : V.PowerCusp f)
    {b : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup b ≤ Γ)
    (η : Path (M.point P.center) (M.point b))

variable (A : Mat r) (C : polarizedFrames V.weight V.label (V.Q b)) [Finite (flagStabilizer Γ C)]
    (he : ∀ p, step V.label C.val p = (V.transportChange η).l.mulVec '' step V.label A p)

def Matches (A : Mat r) (Γ : Subgroup (RationalChange r)) (e : Fin c → RationalChange r) : Prop :=
  Function.Injective e ∧ ∀ i, e i ∈ P.localGroup η Γ ∧ ∀ p, (e i).l.mulVec '' step V.label A p = step V.label A p

omit [IrreducibleSpace X] in
include he in
theorem matches_of_le (hc : c ≤ Nat.card (flagStabilizer Γ C)) :
    ∃ e : Fin c → RationalChange r, P.Matches η A Γ e := by
  classical
  let t := V.transportChange η
  let K := flagStabilizer Γ C
  letI := Fintype.ofFinite K
  let j : Fin c → K := (Fintype.equivFin K).symm ∘ Fin.castLE (show c ≤ Fintype.card K by simpa only [Nat.card_eq_fintype_card] using hc)
  have hj : Function.Injective j := (Fintype.equivFin K).symm.injective.comp (Fin.castLE_injective _)
  let e := fun i => t⁻¹ * (j i).val * t
  have hh (i) : t * e i * t⁻¹ = (j i).val := by simp [e,mul_assoc]
  refine ⟨e,fun i l h => hj (Subtype.ext ?_),fun i => (P.conjugate_stabilizer η he _).mp ?_⟩
  · rw [← hh,← hh,h]
  rw [hh]
  exact (j i).property

omit [IrreducibleSpace X] in
include he in
theorem enumerate_matches {e : Fin c → RationalChange r} (h : P.Matches η A Γ e) :
    c ≤ Nat.card (flagStabilizer Γ C) ∧ (c = Nat.card (flagStabilizer Γ C) →
      ∃ J : Fin c ≃ flagStabilizer Γ C, ∀ i, (J i).val = V.transportChange η * e i * (V.transportChange η)⁻¹) := by
  let t := V.transportChange η
  let j : Fin c → flagStabilizer Γ C := fun i => ⟨t * e i * t⁻¹,(P.conjugate_stabilizer η he _).mpr (h.2 i)⟩
  have hj : Function.Injective j := fun i l h' => h.1 (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h')))
  refine ⟨by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective j hj,fun hc => ?_⟩
  have hb : Function.Bijective j := (Nat.bijective_iff_injective_and_card j).mpr ⟨hj,(Nat.card_fin c).trans hc⟩
  exact ⟨Equiv.ofBijective j hb,fun _ => rfl⟩

end
end ZilberPink.Coordinates.Variation.PowerCusp
