import ZilberPink.GaugeCorrectionInner
import ZilberPink.LieDescentUnique

/-!
# A loop-centralizing correction for a second flat bracket
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix Fuchsian
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {T C : Mat D.s}

private theorem commute_ad_bracket (h : D.E.PreservesBracket T) (x) :
    D.E.adjointMap ℂ (T.mulVec x) * T = T * D.E.adjointMap ℂ x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  rw [← mulVec_mulVec,← mulVec_mulVec,D.E.adjoint_mulVec,D.E.adjoint_mulVec,h]

private theorem intertwines_loops (hd : T.det ≠ 0)
    (h : ∀ x, D.E.adjointMap ℂ (C.mulVec x) = T * D.E.adjointMap ℂ x * T⁻¹)
    {A : Mat D.s} (ha : A.det ≠ 0) (hA : D.E.PreservesBracket A)
    (hB : D.E.PreservesBracket (T*A*T⁻¹)) : Commute (T⁻¹*C) A := by
  let B := T*A*T⁻¹
  have hu := isUnit_iff_ne_zero.mpr hd
  have he : B*T = T*A := by rw [show B = T*A*T⁻¹ from rfl,mul_assoc,nonsing_inv_mul _ hu,mul_one]
  have hk (x) : D.E.adjointMap ℂ (C.mulVec x)*T = T*D.E.adjointMap ℂ x := by
    rw [h,mul_assoc,nonsing_inv_mul _ hu,mul_one]
  have hg : C*A = B*C := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← mulVec_mulVec,← mulVec_mulVec]
    apply D.adjointMap_injective ℂ
    have ht : D.E.adjointMap ℂ (C.mulVec (A.mulVec x)) * (T*A) =
        D.E.adjointMap ℂ (B.mulVec (C.mulVec x)) * (T*A) := by
      calc
        _ = T*A*D.E.adjointMap ℂ x := by rw [← mul_assoc,hk,mul_assoc,D.commute_ad_bracket hA,← mul_assoc]
        _ = _ := by
          rw [← he,← mul_assoc _ B T,D.commute_ad_bracket (T := B) hB,mul_assoc B _ T,hk,mul_assoc]
    have hta : IsUnit (T*A).det := by rw [det_mul]; exact hu.mul (isUnit_iff_ne_zero.mpr ha)
    simpa only [mul_assoc _ (T*A),mul_nonsing_inv _ hta,mul_one] using congrArg (· * (T*A)⁻¹) ht
  change (T⁻¹*C)*A = A*(T⁻¹*C)
  rw [mul_assoc,hg,show B = T*A*T⁻¹ from rfl]
  simp only [mul_assoc,nonsing_inv_mul_cancel_left _ _ hu]

theorem correct_flat_bracket {b : Vec D.s → Vec D.s → Vec D.s} (hd : T.det ≠ 0)
    (hT : BracketMap T b (D.E.br ℂ))
    (h : ∀ e ∈ D.moving.variation.monodromyGroup z, BracketMap e.l b b) :
    ∃ K : Mat D.s, K.det ≠ 0 ∧ BracketMap K (D.E.br ℂ) b ∧
      ∀ e ∈ D.moving.variation.monodromyGroup z, Commute K e.l := by
  have hA (e) (he : e ∈ D.moving.variation.monodromyGroup z) : D.E.PreservesBracket (T*e.l*T⁻¹) :=
    (hT.mul (h e he)).mul (hT.inv hd)
  obtain ⟨C,hc,hC,he⟩ := D.exists_adjoint_intertwiner hd hA
  have hh : BracketMap C (D.E.br ℂ) (D.E.br ℂ) := hC
  refine ⟨T⁻¹*C,?_,(hT.inv hd).mul hh,?_⟩
  · rw [det_mul]
    exact mul_ne_zero (T.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hd)).ne_zero hc
  rintro _ ⟨γ,rfl⟩
  exact D.intertwines_loops hd he (D.moving.variation.transportChange γ).det_left_ne_zero
    (D.transport_preserves_bracket γ) (hA _ ⟨γ,rfl⟩)

end
end ZilberPink.Coordinates.Variation.MonodromySplit
