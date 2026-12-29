import ZilberPink.HodgeTensors.Slots
import ZilberPink.HodgeTensors.Fourth
import ZilberPink.HodgeTensors.Families

/-!
# Bounded contractions on pairs of tensor positions

## Contracting two maps into a polarized space

In orthonormal frames the contraction is an ordinary Gram matrix.
The entry bound does not depend on the dimension of the target.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Intrinsic
noncomputable section
variable {n : ℕ} {J : Type} [Fintype J]
    {S U W : Mat n} {R V D : Matrix J J ℂ} {F G : Matrix J (Fin n) ℂ}

def contract (S : Mat n) (R : Matrix J J ℂ) (F G : Matrix J (Fin n) ℂ) : Mat n :=
  S⁻¹ * Fᴴ * R * G

open private integral_mul from ZilberPink.PointBounds.TensorTests in
theorem integral_contract {b c : ℂ} (hs : FixedSpan.Integral (b • S⁻¹))
    (hr : FixedSpan.Integral (c • R)) (hf : FixedSpan.Integral F) (hg : FixedSpan.Integral G) :
    FixedSpan.Integral ((b * c) • contract S R F G) := by
  have he : FixedSpan.Integral Fᴴ := by
    intro i j
    obtain ⟨z, hz⟩ := hf j i
    exact ⟨z, by simp [conjTranspose_apply, ← hz]⟩
  have h := integral_mul (integral_mul (integral_mul hs he) hr) hg
  simpa only [contract, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm] using h

private theorem cancel_contract (hs : IsUnit S.det) :
    S * contract S R F G = Fᴴ * R * G := by
  simp only [contract, ← Matrix.mul_assoc, S.mul_nonsing_inv hs, Matrix.one_mul]

theorem contract_commute (hs : IsUnit S.det) (hw : IsUnit W.det)
    (hW : Wᴴ * S * W = S) (hD : Dᴴ * R * D = R) (hf : F * W = D * F) (hg : G * W = D * G) :
    W * contract S R F G = contract S R F G * W := by
  have h : (Wᴴ * S) * (contract S R F G * W) = (Wᴴ * S) * (W * contract S R F G) := by
    calc
      _ = Wᴴ * (S * contract S R F G) * W := by simp only [Matrix.mul_assoc]
      _ = (F * W)ᴴ * R * (G * W) := by rw [cancel_contract hs, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Fᴴ * (Dᴴ * R * D) * G := by rw [hf, hg, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hD, ← Matrix.mul_assoc (Wᴴ * S), hW, cancel_contract hs]
  have hU : IsUnit (Wᴴ * S).det := by rw [det_mul, det_conjTranspose]; exact hw.star.mul hs
  exact ((isUnit_iff_isUnit_det _).mpr hU).mul_left_cancel h.symm

theorem contract_frame (hs : IsUnit S.det) (hu : IsUnit U.det)
    (hU : Uᴴ * U = Wᴴ * S) (hV : Vᴴ * V = Dᴴ * R) (hf : F * W = D * F)
    {A B : Matrix J (Fin n) ℂ} (ha : A * U = V * F) (hb : B * U = V * G) :
    U * contract S R F G * U⁻¹ = Aᴴ * B := by
  have h : Uᴴ * (U * contract S R F G) = Uᴴ * ((Aᴴ * B) * U) := by
    calc
      _ = Wᴴ * (Fᴴ * R * G) := by rw [← Matrix.mul_assoc, hU, Matrix.mul_assoc, cancel_contract hs]
      _ = (F * W)ᴴ * R * G := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Fᴴ * (Vᴴ * V) * G := by rw [hf, conjTranspose_mul, hV]; simp only [Matrix.mul_assoc]
      _ = (A * U)ᴴ * (B * U) := by rw [ha, hb, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have ht : IsUnit Uᴴ.det := by rw [det_conjTranspose]; exact hu.star
  rw [((isUnit_iff_isUnit_det _).mpr ht).mul_left_cancel h, Matrix.mul_assoc, U.mul_nonsing_inv hu, mul_one]

theorem gram_bound {M : ℝ} {s t : Fin n} (hf : ∑ j, ‖F j s‖^2 ≤ M)
    (hg : ∑ j, ‖G j t‖^2 ≤ M) : ‖(Fᴴ * G) s t‖ ≤ M := by
  calc
    _ ≤ ∑ j, ‖F j s‖ * ‖G j t‖ := by
      simp only [mul_apply, conjTranspose_apply]
      simpa only [norm_mul, norm_star] using norm_sum_le Finset.univ (fun j => star (F j s) * G j t)
    _ ≤ ∑ j, (‖F j s‖^2 + ‖G j t‖^2)/2 := Finset.sum_le_sum fun j _ => by
      linarith only [sq_nonneg (‖F j s‖ - ‖G j t‖)]
    _ ≤ _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]; linarith

private def quad (A B : Mat n) (x : Vec n) := (star x ⬝ᵥ (A * B).mulVec x).re

/-- Positivity with no extra null vectors in the quadratic form. -/
def PositiveIn (A B : Mat n) : Prop :=
  ∀ x, 0 ≤ quad A B x ∧ (quad A B x = 0 → B.mulVec x = 0)

private theorem quad_add (A B C : Mat n) (x : Vec n) :
    quad A (B + C) x = quad A B x + quad A C x := by
  rw [quad, mul_add, add_mulVec, dotProduct_add, Complex.add_re]
  rfl

private theorem quad_zero {A B : Mat n} {x : Vec n} (h : B.mulVec x = 0) : quad A B x = 0 := by
  rw [quad, ← mulVec_mulVec, h, mulVec_zero, dotProduct_zero, Complex.zero_re]

private theorem positive_sum {A B C : Mat n} (hb : PositiveIn A B) (hc : PositiveIn A C) :
    PositiveIn A (B + C) ∧ (B + C).mulVecLin.ker ≤ B.mulVecLin.ker ⊓ C.mulVecLin.ker := by
  have h (x) (hx : quad A (B + C) x = 0) : B.mulVec x = 0 ∧ C.mulVec x = 0 := by
    rw [quad_add, add_eq_zero_iff_of_nonneg (hb x).1 (hc x).1] at hx
    exact ⟨(hb x).2 hx.1, (hc x).2 hx.2⟩
  refine ⟨fun x => ⟨?_, fun hx => ?_⟩, fun x hx => h x (quad_zero hx)⟩
  · rw [quad_add]; exact add_nonneg (hb x).1 (hc x).1
  rw [add_mulVec, (h x hx).1, (h x hx).2, add_zero]

/-- A minimal kernel among the positive tests annihilating the
grading is already their common kernel. -/
theorem common_kernel (A : Mat n) (Z : Submodule ℂ (Mat n)) (g : Vec n) :
    ∃ B ∈ Z, B.mulVec g = 0 ∧ ∀ C ∈ Z, C.mulVec g = 0 → PositiveIn A C →
      B.mulVecLin.ker ≤ C.mulVecLin.ker := by
  let T := {B ∈ Z | B.mulVec g = 0 ∧ PositiveIn A B}
  have hT : T.Nonempty := ⟨0, Z.zero_mem, zero_mulVec _, fun x => by simp [quad]⟩
  let d := fun B : Mat n => Module.finrank ℂ B.mulVecLin.ker
  obtain ⟨B, hB, he⟩ := Nat.sInf_mem (hT.image d)
  refine ⟨B, hB.1, hB.2.1, fun C hC h₀ hp => ?_⟩
  obtain ⟨hs, hk⟩ := positive_sum hB.2.2 hp
  have ht : B + C ∈ T := ⟨Z.add_mem hB.1 hC, by rw [add_mulVec, hB.2.1, h₀, add_zero], hs⟩
  have hm : d B ≤ d (B + C) := he.trans_le (Nat.sInf_le ⟨_, ht, rfl⟩)
  rw [← Submodule.eq_of_le_of_finrank_le (hk.trans inf_le_left) hm]
  exact hk.trans inf_le_right

theorem positive_contract [DecidableEq J] (hs : IsUnit S.det) (hv : IsUnit V.det)
    (hV : Vᴴ * V = Dᴴ * R) (hf : F * W = D * F) :
    PositiveIn (Wᴴ * S) (contract S R F F) ∧
      (contract S R F F).mulVecLin.ker ≤ F.mulVecLin.ker := by
  have h : (V * F)ᴴ * (V * F) = (Wᴴ * S) * contract S R F F := by
    rw [Matrix.mul_assoc Wᴴ, cancel_contract hs, conjTranspose_mul]
    calc
      _ = Fᴴ * (Vᴴ * V) * F := by simp only [Matrix.mul_assoc]
      _ = (D * F)ᴴ * R * F := by rw [hV, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hf, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have he (x) : quad (Wᴴ * S) (contract S R F F) x = ∑ j, ‖(V * F).mulVec x j‖^2 := by
    rw [quad, ← h, gram_size]
  have hk (x) (hx : quad (Wᴴ * S) (contract S R F F) x = 0) : F.mulVec x = 0 := by
    rw [he] at hx
    have hz : (V * F).mulVec x = 0 := by
      funext j
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hx j (Finset.mem_univ _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    have hh := congrArg V⁻¹.mulVec hz
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, V.nonsing_inv_mul hv, Matrix.one_mul, mulVec_zero] at hh
  refine ⟨fun x => ⟨?_, fun hx => ?_⟩, fun x hx => hk x (quad_zero hx)⟩
  · rw [he]; positivity
  rw [contract, ← mulVec_mulVec, hk x hx, mulVec_zero]

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Small Hodge endomorphisms from a tensor of arbitrary order

Differentiate on two slots separately, then contract using the
polarization. The resulting operator on End(V) commutes with the
Hodge torus. Its length bound is independent of the tensor order.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Tensor EndHodge Intrinsic
open private action_star from ZilberPink.PointBounds.TensorTests
noncomputable section
variable {r m k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}
local notation "q" => Q.map (algebraMap ℚ ℂ)
local notation "S" => Matrix.map (form Q) (algebraMap ℚ ℂ)
local notation "W" => torusOperator w a F Complex.I
local notation "P" => Fin k × Fin m
local notation "ρ" => rho (r := r) m k

variable {v : Word r m k → ℂ} (hF : Polarized w a Q F) (hv : Balanced w a F v)

def slotGram (Q : Matrix (Fin r) (Fin r) ℚ) (v : Word r m k → ℂ) (i j : Fin k × Fin m) :=
  contract ((form Q).map (algebraMap ℚ ℂ)) (rho m k (Q.map (algebraMap ℚ ℂ))) (column i v) (column j v)

include hF in
private theorem circle_unit {z : ℂ} (hz : ‖z‖ = 1) : IsUnit (torusOperator w a F z).det :=
  isUnit_iff_ne_zero.mpr (torus_invertible w a F hF.basis
    (torusOperator_mem w a F hF.basis ((norm_one_iff_star_inv z).mp hz).1))

include hF hv in
theorem column_circle (i : P) {z : ℂ} (hz : ‖z‖ = 1) :
    column i v * action (torusOperator w a F z) = ρ (torusOperator w a F z) * column i v := by
  have h := column_change i v _ (circle_unit hF hz)
  rwa [(unit_circle_fixed_iff w a hF.basis v).mpr hv z hz] at h

include hF hv in
theorem slotGram_hodge (i j : P) {c : ℂ} (hc : FixedSpan.Integral (c • slotGram Q v i j)) :
    c • slotGram Q v i j ∈ HodgeCommutant.integralCommutant (pointGroup w a F) := by
  refine integralCommutant_of_circle hF hc fun z hz => ?_
  let T := torusOperator w a F z
  have ht := circle_unit hF hz
  have he : Tᴴ * q * T = q := by
    obtain ⟨hn, he⟩ := (norm_one_iff_star_inv z).mp hz
    change (T.map (starRingEnd ℂ)).transpose * q * T = q
    rw [torusOperator_conj hF, hF.torusOperator_pull hn, ← mul_zpow, he, mul_inv_cancel₀ hn, _root_.one_zpow, one_smul]
  have hU : (action T)ᴴ * S * action T = S := by
    rw [form_map hF.nondegenerate, ← action_star ht, ← action_mul, ← action_mul, he]
  have hV : (ρ T)ᴴ * ρ q * ρ T = ρ q := by
    rw [← rho_conjTranspose, ← rho_mul, ← rho_mul, he]
  have hh := contract_commute (EndHodge.polarized hF).form_unit
    (isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)) hU hV (column_circle hF hv i hz) (column_circle hF hv j hz)
  rw [Matrix.mul_smul, Matrix.smul_mul, slotGram, hh]

theorem rho_frame {T : Mat r} (he : Tᴴ * T = (W)ᴴ * q) :
    (ρ T)ᴴ * ρ T = (ρ W)ᴴ * ρ q := by
  rw [← rho_conjTranspose, ← rho_mul, he, rho_mul, rho_conjTranspose]

include hF hv in
theorem slotGram_length (i j : P) (hi : IntegralVec v) (c : ℂ)
    (hc : c • slotGram Q v i j ∈ HodgeCommutant.integralCommutant (pointGroup w a F)) :
    (pairing (form (form Q)) (pack (c • slotGram Q v i j)) (pack (c • slotGram Q v i j))).re ≤
      (r * r * ‖c‖ * (Tensor.pair m k Q v v).re)^2 := by
  obtain ⟨T, ht, _, he, hU⟩ := frame hF
  let U := action T
  let D := action W
  let A := c • slotGram Q v i j
  let u := (ρ T).mulVec v
  have hV := rho_frame (m := m) (k := k) he
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  have hd : IsUnit D.det := isUnit_iff_ne_zero.mpr (action_det_ne (circle_unit hF Complex.norm_I).ne_zero)
  have hR : (action U)ᴴ * action U = (action D)ᴴ * (form (form Q)).map (algebraMap ℚ ℂ) := by
    rw [form_map (form_det_ne hF.nondegenerate), ← action_star hu, ← action_star hd, ← action_mul, ← action_mul]
    exact congrArg action hU
  have hz : ∑ t, ‖u t‖^2 = (Tensor.pair m k Q v v).re := by
    rw [← gram_size, hV, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hv.weil_fixed hF.basis, hi.real]
    rfl
  have ha : IntegralVec (pack A) := fun t => hc.1 _ _
  have hD := HodgeCommutant.fixed (rational_pointGroup w a F hF.basis) hc
    (torus_le_pointGroup w a F (torusOperator_mem _ _ _ hF.basis Complex.I_ne_zero))
  have hlen : ∑ t, ‖(action U).mulVec (pack A) t‖^2 =
      (pairing (form (form Q)) (pack A) (pack A)).re := by
    rw [← gram_size, hR, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hD, ha.real, pairing_eq_dotProduct]
  have heq : U * A * U⁻¹ = c • ((column i u)ᴴ * column j u) := by
    unfold A slotGram
    rw [Matrix.mul_smul, Matrix.smul_mul, contract_frame (EndHodge.polarized hF).form_unit hu
      hU hV (column_circle hF hv i Complex.norm_I) (column_change i v T ht) (column_change j v T ht)]
  have hb (s t : Fin (r * r)) : ‖(U * A * U⁻¹) s t‖ ≤ ‖c‖ * (Tensor.pair m k Q v v).re := by
    rw [heq, Matrix.smul_apply, norm_smul, ← hz]
    exact mul_le_mul_of_nonneg_left (gram_bound (column_bound i u s) (column_bound j u t)) (norm_nonneg _)
  rw [← hlen]
  calc
    _ ≤ ∑ _ : Fin ((r * r) * (r * r)), (‖c‖ * (Tensor.pair m k Q v v).re)^2 := Finset.sum_le_sum fun t _ => by
      obtain ⟨u', v', rfl⟩ := exists_index t
      change ‖unpack ((action U).mulVec (pack A)) u' v'‖^2 ≤ _
      rw [action, unpack_mulVec, unpack_pack]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb _ _) _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Recovering the derivative from the contractions

Only the individual contractions have bounded length. Their sum
kills the circle grading and has the kernel of the derivative.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Tensor EndHodge Intrinsic
open private QuadraticLie.infinitesimal_eq from ZilberPink.HodgeHeight.Grading
noncomputable section
variable {r m k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}
local notation "q" => Q.map (algebraMap ℚ ℂ)
local notation "S" => Matrix.map (form Q) (algebraMap ℚ ℂ)
local notation "W" => torusOperator w a F Complex.I
local notation "P" => Fin k × Fin m
local notation "ρ" => rho (r := r) m k

variable {v : Word r m k → ℂ} (hF : Polarized w a Q F) (hv : Balanced w a F v)

private def derivative (v : Word r m k → ℂ) := ∑ i : P, column i v

private theorem derivative_apply (v : Word r m k → ℂ) (X : Mat r) :
    (derivative v).mulVec (pack X) = (QuadraticLie.diff m k X).mulVec v := by
  simp only [derivative, sum_mulVec, column_apply, unpack_pack]
  rw [← sum_mulVec, sum_slot, QuadraticLie.infinitesimal_eq, unpack_pack]

include hF hv in
theorem positive_test {Z : Submodule ℂ (Mat (r * r))}
    (hz : ∀ i j, slotGram Q v i j ∈ Z) :
    ∃ B ∈ Z, B.mulVec (pack (grade w a F)) = 0 ∧ PositiveIn ((action W)ᴴ * S) B ∧
      ∀ X : Mat r, B.mulVec (pack X) = 0 → (QuadraticLie.diff m k X).mulVec v = 0 := by
  let A := derivative v
  have hm : contract S (ρ q) A A ∈ Z := by
    have he : contract S (ρ q) A A = ∑ j, ∑ i, slotGram Q v i j := by
      simp only [A, derivative, slotGram, contract, conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul]
    rw [he]
    exact Z.sum_mem fun j _ => Z.sum_mem fun i _ => hz i j
  have hg : A.mulVec (pack (grade w a F)) = 0 := by
    rw [derivative_apply, QuadraticLie.diff_grade_zero hF.basis hv]
  have hf : A * action W = ρ W * A := by
    simp only [A, derivative, Matrix.sum_mul, Matrix.mul_sum, column_circle hF hv _ Complex.norm_I]
  obtain ⟨T, ht, _, he, _⟩ := frame hF
  have hu : IsUnit (ρ T).det := (isUnit_iff_isUnit_det _).mp (rho_isUnit m k ((isUnit_iff_isUnit_det _).mpr ht))
  obtain ⟨hp, hk⟩ := positive_contract (EndHodge.polarized hF).form_unit hu (rho_frame he) hf
  refine ⟨_, hm, by rw [contract, ← mulVec_mulVec, hg, mulVec_zero], hp, fun X hx => ?_⟩
  rw [← derivative_apply]
  exact hk hx

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## The cost of imposing all short tensor equations

Clear the polarization once. Only the inverse form on End(V) needs
a second denominator. Neither denominator depends on the tensor.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Tensor EndHodge GradingProjector
open scoped ComplexOrder
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {F : Mat r} {L : Submodule ℂ (Mat r)}

def operators (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (F : Mat r) (N : ℕ) :=
  {A ∈ HodgeCommutant.integralCommutant (pointGroup w a F) |
    (pairing (form (form Q)) (pack A) (pack A)).re ≤ (N : ℝ)^2}

theorem joint_kernel (Q : Matrix (Fin r) (Fin r) ℚ) (hi : FixedSpan.Integral (Q.map (algebraMap ℚ ℂ))) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {w a F}, Polarized w a Q F → ∀ H : ℕ,
      ∃ A ∈ Submodule.span ℂ (operators w a Q F (C * H^2)),
        A.mulVec (pack (grade w a F)) = 0 ∧ ∀ X, A.mulVec (pack X) = 0 → X ∈ kernel w a Q F H := by
  by_cases hn : Q.det = 0
  · exact ⟨1, le_rfl, fun {_ _ _} hF => (hF.nondegenerate hn).elim⟩
  let S := (form Q).map (algebraMap ℚ ℂ)
  obtain ⟨b, hb, hS⟩ := FixedSpan.clear (v := S⁻¹) (by
    unfold S
    rw [← EndHodge.map_inv _ (form_det_ne hn)]
    exact fun i j => ⟨_, rfl⟩)
  obtain ⟨C, hC⟩ := exists_nat_gt (r * r*‖b‖)
  refine ⟨C, Nat.cast_pos.mp ((by positivity : 0 ≤ r * r*‖b‖).trans_lt hC), ?_⟩
  intro w a F hF H
  let Y := Submodule.span ℂ (operators w a Q F (C * H^2))
  obtain ⟨A, hA, hg, ha⟩ := common_kernel ((action (torusOperator w a F Complex.I))ᴴ * S) Y (pack (grade w a F))
  refine ⟨A, hA, hg, ?_⟩
  intro X hx m k v hI hB hH
  by_cases h₀ : v = 0
  · rw [h₀, mulVec_zero]
  have hp : 0 ≤ (Tensor.pair m k Q v v).re := (pair_pos hF hI h₀ hB).le.1
  suffices h : ∀ i j, slotGram Q v i j ∈ Y by
    obtain ⟨B, hB', hb', hpos, hker⟩ := positive_test hF hB h
    exact hker X (ha B hB' hb' hpos hx)
  intro i j
  have hz : FixedSpan.Integral (b • slotGram Q v i j) := by
    have h := integral_contract (c := 1) hS (by rw [one_smul]; exact rho_integral m k hi)
      (column_integral i hI) (column_integral j hI)
    simpa only [mul_one] using h
  have ht := slotGram_hodge hF hB i j hz
  have hf : b • slotGram Q v i j ∈ Y := by
    apply Submodule.subset_span
    refine ⟨ht, (slotGram_length hF hB i j hI b ht).trans ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul hC.le hH hp (Nat.cast_nonneg _)) _
  simpa only [inv_smul_smul₀ hb] using Y.smul_mem b⁻¹ hf

end
end ZilberPink.Coordinates.HodgeTensors
