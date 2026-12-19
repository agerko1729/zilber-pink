import ZilberPink.WeilTransport

/-!
# Three independent directions from a square-zero matrix and its metric adjoint
-/

namespace ZilberPink.Coordinates.Transvection

open Matrix Module Function
open scoped ComplexOrder

variable {r : ℕ} {H A B : Mat r}

private theorem zero_of_gram (hH : H.PosDef) (he : A.conjTranspose * H * A = 0) : A = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [zero_mulVec]
  by_contra hn
  have h := (hH.dotProduct_mulVec_pos hn).1
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,he,zero_mulVec,dotProduct_zero] at h
  exact lt_irrefl _ h

theorem sandwich_ne_zero (hH : H.PosDef) (he : A.conjTranspose * H = H * B) (hn : A ≠ 0) :
    A * B * A ≠ 0 := by
  intro hz
  have hh : B.conjTranspose * H = H * A := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hH.isHermitian.eq]
      using congrArg Matrix.conjTranspose he.symm
  have hm : B * A = 0 := by
    apply zero_of_gram hH
    rw [conjTranspose_mul,mul_assoc A.conjTranspose,hh]
    rw [mul_assoc] at hz
    simp only [mul_assoc,hz,mul_zero]
  apply hn
  apply zero_of_gram hH
  rw [he,mul_assoc,hm,mul_zero]

theorem independent (hn : A ≠ 0) (ha : A^2 = 0) (hh : A * B * A ≠ 0)
    {a b c : ℂ} (he : a • A + b • B + c • (A*B - B*A) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hAA : A*A = 0 := by rwa [pow_two] at ha
  have hAB : A * (A * B - B * A) = -(A*B*A) := by rw [mul_sub,← mul_assoc,hAA,zero_mul,zero_sub,mul_assoc]
  have h₁ := congrArg (fun T => A*T) he
  simp only [mul_add,mul_smul_comm,hAA,smul_zero,zero_add,hAB,mul_zero] at h₁
  have h₂ := congrArg (fun T => T*A) h₁
  have h₃ : -(A*B*A)*A = 0 := by rw [neg_mul,mul_assoc,hAA,mul_zero,neg_zero]
  simp only [add_mul,smul_mul_assoc,h₃,smul_zero,add_zero,zero_mul] at h₂
  have hb : b = 0 := (smul_eq_zero.mp h₂).resolve_right hh
  rw [hb,zero_smul,zero_add] at h₁
  have hc : c = 0 := (smul_eq_zero.mp h₁).resolve_right (neg_ne_zero.mpr hh)
  rw [hb,hc,zero_smul,zero_smul,add_zero,add_zero] at he
  exact ⟨(smul_eq_zero.mp he).resolve_right hn,hb,hc⟩

theorem three_le {L : Submodule ℂ (Mat r)} (hA : A ∈ L) (hB : B ∈ L) (hC : A*B-B*A ∈ L)
    (hn : A ≠ 0) (ha : A^2 = 0) (hh : A*B*A ≠ 0) : 3 ≤ finrank ℂ L := by
  let X : Fin 3 → L := ![⟨A,hA⟩,⟨B,hB⟩,⟨A*B-B*A,hC⟩]
  have hi : LinearIndependent ℂ X := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    rw [Fin.sum_univ_three] at hc
    have he : c 0 • A + c 1 • B + c 2 • (A*B-B*A) = 0 := congrArg Subtype.val hc
    obtain ⟨h₀,h₁,h₂⟩ := independent hn ha hh he
    fin_cases i <;> assumption
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

end ZilberPink.Coordinates.Transvection
