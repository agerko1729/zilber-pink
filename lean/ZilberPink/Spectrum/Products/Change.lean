import ZilberPink.Spectrum.Origin.GramVolume
import ZilberPink.Spectrum.Products.Channel

/-!
# Orthogonal coordinates for complementary rows

The top rows of a basis and the conjugates of the complementary
dual rows are orthogonal. Normalizing each family separately gives
a unitary basis. The remaining triangular change of coordinates
accounts for the log determinant in §B4 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
noncomputable section
variable {S C : Type} [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]

theorem exists_dual_basis (G : Matrix (S ⊕ C) (S ⊕ C) ℂ) (hG : G.det ≠ 0) :
    ∃ (U : Matrix (S ⊕ C) (S ⊕ C) ℂ) (B : Matrix S S ℂ) (D : Matrix C C ℂ),
      U.det ≠ 0 ∧ U * Uᴴ = 1 ∧ B.det ≠ 0 ∧ D.det ≠ 0 ∧
      G.submatrix Sum.inl id = B * U.submatrix Sum.inl id ∧
      (G⁻¹)ᵀ.submatrix Sum.inr id = D * (U⁻¹)ᵀ.submatrix Sum.inr id ∧
      Real.log ‖G.det‖ = Real.log ‖B.det‖ - Real.log ‖D.det‖ := by
  let X := G.submatrix Sum.inl id
  let Y := G.submatrix Sum.inr id
  let Z := (G⁻¹)ᴴ.submatrix Sum.inr id
  have hunit := isUnit_iff_ne_zero.mpr hG
  have hf : Full G := rank_of_isUnit G ((isUnit_iff_isUnit_det _).mpr hunit)
  have hz : Full (G⁻¹)ᴴ := by
    apply rank_of_isUnit
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp [det_conjTranspose, det_nonsing_inv, hG]
  obtain ⟨B,T,hB,hT,hX,_⟩ := Origin.decouple X (hf.submatrix Sum.inl_injective)
  obtain ⟨E,R,hE,hR,hZ,_⟩ := Origin.decouple Z (hz.submatrix Sum.inr_injective)
  have he : (Eᴴ).det ≠ 0 := by simpa [det_conjTranspose] using hE
  have hcolumn : Rᴴ * Eᴴ = G⁻¹.submatrix id Sum.inr := by
    simp only [← conjTranspose_mul,hZ,Z,conjTranspose_submatrix,conjTranspose_conjTranspose]
  have h0 : X * Rᴴ * Eᴴ = 0 := by
    rw [Matrix.mul_assoc,hcolumn]
    change (G * G⁻¹).submatrix Sum.inl Sum.inr = 0
    rw [mul_nonsing_inv G hunit]
    ext i j
    simp
  have h1 : Y * Rᴴ * Eᴴ = 1 := by
    rw [Matrix.mul_assoc,hcolumn]
    change (G * G⁻¹).submatrix Sum.inr Sum.inr = 1
    rw [mul_nonsing_inv G hunit]
    ext i j
    simp [one_apply]
  have hXR : X * Rᴴ = 0 := by
    rw [← mul_nonsing_inv_cancel_right Eᴴ (X*Rᴴ) (isUnit_iff_ne_zero.mpr he),h0,Matrix.zero_mul]
  have hTR : T * Rᴴ = 0 := by
    rw [← nonsing_inv_mul_cancel_left B (T*Rᴴ) (isUnit_iff_ne_zero.mpr hB),
      ← Matrix.mul_assoc B,hX,hXR,Matrix.mul_zero]
  have hRT : R * Tᴴ = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg conjTranspose hTR
  let U := fromRows T R
  have hu : U * Uᴴ = 1 := by
    unfold U
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
      hT,hR,hTR,hRT,fromBlocks_one]
  have hnorm : ‖U.det‖ = 1 := by
    have hh := congrArg norm (congrArg det hu)
    rw [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at hh
    nlinarith [norm_nonneg U.det]
  have hu' : U.det ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)
  refine ⟨U,B,(Eᴴ)ᵀ,hu',hu,hB,by rwa [det_transpose],hX.symm,?_,?_⟩
  · rw [inv_eq_right_inv hu,← transpose_submatrix,← transpose_submatrix,
      ← transpose_mul,← hcolumn]
    rfl
  · have htri : G * Uᴴ = fromBlocks B 0 (Y * Tᴴ) (Eᴴ)⁻¹ := by
      unfold U
      rw [show G = fromRows X Y from (fromRows_toRows G).symm,
        conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
        hXR,← inv_eq_left_inv h1,← hX,Matrix.mul_assoc,hT,Matrix.mul_one]
    have hh := congrArg norm (congrArg det htri)
    rw [det_mul,det_conjTranspose,norm_mul,norm_star,hnorm,mul_one,
      det_fromBlocks_zero₁₂,det_nonsing_inv,Ring.inverse_eq_inv,norm_mul,norm_inv] at hh
    rw [det_transpose,hh,← div_eq_mul_inv,
      Real.log_div (norm_ne_zero_iff.mpr hB) (norm_ne_zero_iff.mpr he)]

end
end ZilberPink.Spectrum.Presentation

/-!
## Basis changes for a complementary pair of volumes

In the coordinates of a unitary basis, the difference of the
uncorrected totals changes by the temperature times the log
determinant of the original basis. See §B4 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Matrix Presentation
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

namespace Complement
variable {κ : Type} [Fintype κ] {D : κ → Type}
    (G : Matrix (I ⊕ J) (I ⊕ J) ℂ) (u : (I ⊕ J) ↪ ∀ j, D j)

def part := G.submatrix Sum.inl id * labels u

variable [DecidableEq I] [DecidableEq J]

def rest := ((G⁻¹)ᵀ * labels u).submatrix Sum.inr id

variable [DecidableEq κ] [∀ j, Fintype (D j)]

theorem labels_full {L : Type} [Fintype L] (v : L ↪ ∀ j, D j) : Full (labels v) := by
  classical
  have he : (labels v).submatrix id v = 1 := by
    ext i j
    simp [labels,one_apply,v.injective.eq_iff,eq_comm]
  refine le_antisymm (rank_le_card_height _) ?_
  simpa only [he,rank_one] using rank_submatrix_le (labels v) id v

theorem part_full (hG : G.det ≠ 0) : Full (part G u) := by
  have hf : Full G := rank_of_isUnit G ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hG))
  exact (hf.submatrix Sum.inl_injective).mul (labels_full u)

theorem rest_full (hG : G.det ≠ 0) : Full (rest G u) := by
  have hf : Full (G⁻¹)ᵀ := by
    apply rank_of_isUnit
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    simp [det_transpose,det_nonsing_inv,hG]
  exact (hf.mul (labels_full u)).submatrix Sum.inr_injective

end Complement

namespace Presentation.Data
open Complement
variable (P : Data) {D : P.κ → Type} [∀ j, Fintype (D j)]

/-- Uncorrected row total, with the empty system assigned zero. -/
abbrev rowVolume (A : Matrix I (∀ j, D j) ℂ) :=
  (Fintype.card I:ℝ) * P.eval.hubVolume P.positive P.nonneg (Placement.plane P.h) P.place (Raw.rows D A)

theorem rowVolume_mul [DecidableEq I] (A : Matrix I (∀ j, D j) ℂ) (hA : Full A)
    (B : Matrix I I ℂ) (hB : B.det ≠ 0) :
    P.rowVolume (B*A) = P.rowVolume A + P.τ*Real.log ‖B.det‖ := by
  have he (T : Matrix I (∀ j, D j) ℂ) :
      P.eval.rowTotal P.positive P.nonneg P.h P.place (Fintype.card I) D T = P.rowVolume T := by
    change P.rowVolume T - _ * (Real.log (Fintype.card I) - Real.log (Fintype.card I)) = _
    rw [sub_self,mul_zero,sub_zero]
  rw [← he,← he,P.eval.rowTotal_mul P.positive P.nonneg P.pair _ _ _ _ _ _ hB hA]

theorem complement_basis [DecidableEq I] [DecidableEq J]
    (G : Matrix (I ⊕ J) (I ⊕ J) ℂ) (u : (I ⊕ J) ↪ ∀ j, D j) (hG : G.det ≠ 0) :
    ∃ U : Matrix (I ⊕ J) (I ⊕ J) ℂ, U.det ≠ 0 ∧ U*Uᴴ = 1 ∧
      P.rowVolume (part G u) - P.opposite.rowVolume (rest G u) =
        P.rowVolume (part U u) - P.opposite.rowVolume (rest U u) + P.τ*Real.log ‖G.det‖ := by
  obtain ⟨U,B,C,hu,hunit,hb,hc,h₁,h₂,he⟩ := exists_dual_basis G hG
  refine ⟨U,hu,hunit,?_⟩
  have hl : part G u = B * part U u := by rw [part,h₁,Matrix.mul_assoc,part]
  have hr : rest G u = C * rest U u := by
    change (G⁻¹)ᵀ.submatrix Sum.inr id * labels u = C * ((U⁻¹)ᵀ.submatrix Sum.inr id * labels u)
    rw [h₂,Matrix.mul_assoc]
  erw [hl,hr,P.rowVolume_mul _ (part_full U u hu) B hb,
    P.opposite.rowVolume_mul _ (rest_full U u hu) C hc,he,show P.opposite.τ = P.τ from rfl]
  rw [mul_sub,add_sub_add_comm]
  rfl

end Presentation.Data
end
end ZilberPink.Spectrum

/-!
## Interchanging complementary rows

Use the dual basis and reverse the order of the two sets of
slots. The wire blocks and their alphabets are unchanged.
Exchanging the hubs twice gives the original row volume,
as required for the reverse inequality in §B4 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Matrix
noncomputable section
variable {I J : Type}

namespace Complement
variable {κ : Type} {D : κ → Type}

def swapLabels (u : (I ⊕ J) ↪ ∀ j, D j) : (J ⊕ I) ↪ ∀ j, D j :=
  (Equiv.sumComm J I).toEmbedding.trans u

def Blocks.swap {u : (I ⊕ J) ↪ ∀ j, D j} (B : Blocks u) : Blocks (swapLabels u) :=
  { B with
    rows := B.rows.trans (Equiv.sumComm J I).symm
    word := fun i x => by
      change u ((Equiv.sumComm J I) ((Equiv.sumComm J I).symm (B.rows ⟨i,x⟩))) = _
      rw [Equiv.apply_symm_apply,B.word] }

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (G : Matrix (I ⊕ J) (I ⊕ J) ℂ) (u : (I ⊕ J) ↪ ∀ j, D j)
local notation "e" => Equiv.sumComm J I

def exchange := (G⁻¹)ᵀ.submatrix e e

theorem exchange_det (hg : G.det ≠ 0) : (exchange G).det ≠ 0 := by
  rw [exchange,det_submatrix_equiv_self,det_transpose,det_nonsing_inv]
  simpa using hg

theorem exchange_unit (hg : G*Gᴴ = 1) : exchange G * (exchange G)ᴴ = 1 := by
  have he : (Gᴴᵀ)ᴴ = Gᵀ := by ext; simp
  rw [exchange,inv_eq_right_inv hg,conjTranspose_submatrix,submatrix_mul_equiv,
    he,← transpose_mul,hg,transpose_one]
  ext i j
  simp only [submatrix_apply,one_apply,(Equiv.sumComm J I).injective.eq_iff]

variable [Fintype κ]

theorem part_exchange : part (exchange G) (swapLabels u) = rest G u := by
  change (G⁻¹)ᵀ.submatrix Sum.inr e * (labels u).submatrix e id = _
  exact submatrix_mul_equiv _ _ _ _ _

theorem rest_exchange (hg : G.det ≠ 0) : rest (exchange G) (swapLabels u) = part G u := by
  rw [rest,exchange,inv_submatrix_equiv,transpose_submatrix,transpose_nonsing_inv,
    transpose_transpose,nonsing_inv_nonsing_inv G (isUnit_iff_ne_zero.mpr hg)]
  change G.submatrix Sum.inl e * (labels u).submatrix e id = _
  exact submatrix_mul_equiv _ _ _ _ _

end Complement

theorem Presentation.Data.rowVolume_opposite_opposite (P : Presentation.Data)
    [Fintype I] {D : P.κ → Type} [∀ j, Fintype (D j)] (A : Matrix I (∀ j, D j) ℂ) :
    P.opposite.opposite.rowVolume A = P.rowVolume A := by
  unfold Presentation.Data.rowVolume Adelic.Evaluation.hubVolume
  apply congrArg (fun f => (Fintype.card I:ℝ) * Filter.limUnder Filter.atTop f)
  funext a
  unfold Adelic.Evaluation.hubLog
  erw [P.opposite.opposite_price,P.opposite_price,neg_neg]
  rfl

end
end ZilberPink.Spectrum
