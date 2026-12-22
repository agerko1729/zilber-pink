import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

/-!
# A clearing integer from the first nonzero coefficient

If a matrix kills the image of an integral operator and fixes its
kernel, the first nonzero characteristic coefficient clears the
matrix. Entry estimates can be made in any similar complex frame.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix Polynomial
noncomputable section

variable {n : ℕ}

private abbrev cast := (Int.castRingHom ℂ).mapMatrix (m := Fin n)

theorem coeff_clears (A : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) ℂ)
    (hp : P * cast A = 0) (hf : ∀ x, (cast A).mulVec x = 0 → P.mulVec x = x) :
    ∃ j ≤ n, A.charpoly.coeff j ≠ 0 ∧
      ∃ T, cast T = (A.charpoly.coeff j : ℂ) • P := by
  have aux (m : ℕ) (p : Polynomial ℤ) (hm : p.coeff m ≠ 0) (ha : A * aeval A p = 0) :
      ∃ j ≤ m, p.coeff j ≠ 0 ∧ ∃ T, cast T = (p.coeff j : ℂ) • P := by
    induction m using Nat.strong_induction_on generalizing p with
    | h m ih =>
      have he : aeval A p = A * aeval A p.divX + p.coeff 0 • 1 := by
        simpa only [map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
          using congrArg (aeval A) (X_mul_divX_add p).symm
      have h : cast (aeval A p) = (p.coeff 0 : ℂ) • P := by
        have hh : P * cast (aeval A p) = cast (aeval A p) := by
          refine Matrix.ext_iff_mulVec.mpr fun v => ?_
          rw [←mulVec_mulVec]
          apply hf
          rw [mulVec_mulVec,←map_mul,ha,map_zero,zero_mulVec]
        rw [←hh,he,map_add,map_mul,map_zsmul,map_one,mul_add,←mul_assoc,hp,zero_mul,
          zero_add,←Int.cast_smul_eq_zsmul ℂ,mul_smul_comm,mul_one]
      by_cases hz : p.coeff 0 = 0
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 from fun e => hm (e ▸ hz))
        rw [he,hz,zero_smul,add_zero,Int.cast_zero,zero_smul] at h
        have hh : A * aeval A p.divX = 0 := by
          ext i j
          exact Int.cast_eq_zero.mp (congrFun (congrFun h i) j)
        obtain ⟨j,hj,hc,T,hT⟩ := ih k (by omega) p.divX (by rwa [coeff_divX]) hh
        rw [coeff_divX] at hc hT
        exact ⟨j+1,by omega,hc,T,hT⟩
      · exact ⟨0,Nat.zero_le m,hz,_,h⟩
  apply aux n _ _ (by rw [aeval_self_charpoly,mul_zero])
  have h := A.charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim,Fintype.card_fin] at h
  rw [h]
  exact one_ne_zero

private theorem coeff_bound (n : ℕ) :
    ∃ C : ℕ, ∀ (B : Matrix (Fin n) (Fin n) ℂ) (M : ℝ), 1 ≤ M → (∀ i j, ‖B i j‖ ≤ M) →
      ∀ j ≤ n, ‖B.charpoly.coeff j‖ ≤ C * M^n := by
  let f := fun j => (Matrix.charpoly.univ ℂ (Fin n)).coeff j
  choose c hc using fun j => exists_nat_ge (∑ e ∈ (f j).support, ‖(f j).coeff e‖)
  refine ⟨(Finset.range (n+1)).sup c,fun B M hM hb j hj => ?_⟩
  let x := fun s : Fin n × Fin n => B s.1 s.2
  have hx : MvPolynomial.eval x (f j) = B.charpoly.coeff j :=
    Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (RingHom.id ℂ) x j
  have hd : (f j).totalDegree ≤ n := (Matrix.charpoly.univ_coeff_isHomogeneous ℂ (Fin n)
    j (n-j) (by simpa using Nat.add_sub_of_le hj)).totalDegree_le.trans (Nat.sub_le _ _)
  have hle : (c j : ℝ) ≤ (Finset.range (n+1)).sup c :=
    Nat.cast_le.mpr (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  apply le_trans _ (mul_le_mul_of_nonneg_right ((hc j).trans hle) (by positivity))
  rw [←hx,MvPolynomial.eval_eq,Finset.sum_mul]
  apply norm_sum_le_of_le
  intro e he
  rw [norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ i ∈ e.support, M ^ e i := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb _ _) _)
    _ = M ^ (∑ i ∈ e.support, e i) := Finset.prod_pow_eq_pow_sum ..
    _ ≤ _ := pow_le_pow_right₀ hM ((MvPolynomial.le_totalDegree he).trans hd)

theorem kernel_denominator (n : ℕ) :
    ∃ C : ℕ, ∀ (A : Matrix (Fin n) (Fin n) ℤ) (P B : Matrix (Fin n) (Fin n) ℂ),
      P * A.map (Int.castRingHom ℂ) = 0 →
      (∀ x, (A.map (Int.castRingHom ℂ)).mulVec x = 0 → P.mulVec x = x) →
      (A.map (Int.castRingHom ℂ)).charpoly = B.charpoly →
      ∀ M : ℕ, 1 ≤ M → (∀ i j, ‖B i j‖ ≤ M) →
      ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ C*M^n ∧ ∃ T : Matrix (Fin n) (Fin n) ℤ,
        T.map (Int.castRingHom ℂ) = (d:ℂ) • P := by
  obtain ⟨C,h⟩ := coeff_bound n
  refine ⟨C,fun A P B hp hf he M hm hb => ?_⟩
  obtain ⟨j,hj,hd,T,hT⟩ := coeff_clears A P hp hf
  refine ⟨_,hd,?_,T,hT⟩
  have hs := h B M (by exact_mod_cast hm) hb j hj
  rw [←he,charpoly_map,Polynomial.coeff_map] at hs
  change ‖(A.charpoly.coeff j : ℂ)‖ ≤ _ at hs
  rw [Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs] at hs
  exact_mod_cast hs

end
end ZilberPink.Coordinates.Intrinsic

/-!
# Polarized adjoints in orthonormal coordinates

The matrix used for clearing is formed with fixed rational
polarizations. A simultaneous twist makes it an ordinary Gram
matrix in a frame where the tests are short.
-/

namespace ZilberPink.Coordinates.Intrinsic

open Matrix
noncomputable section
variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
local notation "E" => Fin n

theorem gram_size (B : Matrix I J ℂ) (v : J → ℂ) :
    (star v ⬝ᵥ (Bᴴ*B).mulVec v).re = ∑ i, ‖B.mulVec v i‖^2 := by
  rw [←mulVec_mulVec,dotProduct_mulVec,←star_mulVec]
  simp only [dotProduct,Complex.re_sum,Pi.star_apply,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  simp

private theorem gram_kernel (F : I → Matrix J E ℂ) (x : E → ℂ)
    (hx : (∑ i, (F i)ᴴ*F i).mulVec x = 0) (i : I) : (F i).mulVec x = 0 := by
  have h : (∑ i, ∑ j, ‖(F i).mulVec x j‖^2) = 0 := by
    simp only [←gram_size,←Complex.re_sum,←dotProduct_sum,←sum_mulVec,hx,dotProduct_zero,Complex.zero_re]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp h i (Finset.mem_univ _)
  funext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hi j (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

private theorem gram_bound (F : I → Matrix J E ℂ) (H : ℕ) (hh : ∀ i j k, ‖F i j k‖ ≤ H) (a b : E) :
    ‖(∑ i, (F i)ᴴ*F i) a b‖ ≤ (Fintype.card I * Fintype.card J * H^2 : ℕ) := by
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply]
  calc
    _ ≤ ∑ _ : I, ∑ _ : J, (H:ℝ)^2 := by
      apply norm_sum_le_of_le
      intro i _
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul,norm_star,pow_two]
      exact mul_le_mul (hh i j a) (hh i j b) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

private theorem change_gram [DecidableEq J]
    (S D U : Matrix E E ℂ) (R L T : Matrix J J ℂ)
    (hS : IsUnit S.det) (hU : IsUnit U.det) (h₁ : Uᴴ*U = Dᴴ*S) (h₂ : Tᴴ*T = Lᴴ*R)
    (F G : Matrix J E ℂ) (hf : F*D = L*F) (hg : G*U = T*F) :
    U*(S⁻¹*Fᴴ*R*F) = (Gᴴ*G)*U := by
  have hu : IsUnit Uᴴ.det := by rw [det_conjTranspose]; exact hU.star
  apply (isUnit_iff_isUnit_det _).mpr hu |>.mul_left_cancel
  calc
    _ = Dᴴ*Fᴴ*R*F := by simp only [←Matrix.mul_assoc,h₁]; rw [Matrix.mul_assoc Dᴴ,mul_nonsing_inv _ hS,mul_one]
    _ = (T*F)ᴴ*(T*F) := by
      rw [←conjTranspose_mul,hf,conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc Fᴴ,←h₂]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [←hg,conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- The scale a clears the fixed polarizations. The two frame changes
need no entry or denominator bound. -/
theorem polarized_denominator (n : ℕ) :
    ∃ C : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
      (S D U P : Matrix (Fin n) (Fin n) ℂ) (R L T : Matrix J J ℂ)
      (F G : I → Matrix J (Fin n) ℂ),
      IsUnit S.det → IsUnit U.det → IsUnit T.det →
      Uᴴ*U = Dᴴ*S → Tᴴ*T = Lᴴ*R →
      (∀ i, F i*D = L*F i) → (∀ i, G i*U = T*F i) →
      S*P = Pᴴ*S → (∀ i, F i*P = 0) →
      (∀ x, (∀ i, (F i).mulVec x = 0) → P.mulVec x = x) →
      ∀ (a : ℂ) (A : Matrix (Fin n) (Fin n) ℤ), a ≠ 0 →
      A.map (Int.castRingHom ℂ) = a • ∑ i, S⁻¹*(F i)ᴴ*R*F i →
      ∀ H : ℕ, ‖a‖ ≤ H → (∀ i j k, ‖G i j k‖ ≤ H) →
      ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ C*(1+Fintype.card I * Fintype.card J * H^3)^n ∧
        ∃ Z : Matrix (Fin n) (Fin n) ℤ, Z.map (Int.castRingHom ℂ) = (d:ℂ) • P := by
  obtain ⟨C,h⟩ := kernel_denominator n
  refine ⟨C,fun {I J} _ _ _ S D U P R L T F G hS hU hT h₁ h₂ hf hg hp hfp hk a A ha he H hH hh => ?_⟩
  let B := a • ∑ i, (G i)ᴴ*G i
  have hu : U*A.map (Int.castRingHom ℂ) = B*U := by
    rw [he,mul_smul_comm,show B = a • _ from rfl,smul_mul_assoc,Matrix.mul_sum,Matrix.sum_mul]
    exact congrArg (a • ·) (Finset.sum_congr rfl fun i _ => change_gram S D U R L T hS hU h₁ h₂ _ _ (hf i) (hg i))
  apply h A P B _ _ _ _ (Nat.le_add_right 1 _) _
  · rw [he,mul_smul_comm,Matrix.mul_sum]
    have hi (i) : P*(S⁻¹*(F i)ᴴ*R*F i) = 0 := by
      apply (isUnit_iff_isUnit_det _).mpr hS |>.mul_left_cancel
      simp only [←Matrix.mul_assoc,hp,mul_zero]
      rw [Matrix.mul_assoc Pᴴ,mul_nonsing_inv _ hS,mul_one,←conjTranspose_mul,hfp,conjTranspose_zero]
      simp
    simp only [hi,Finset.sum_const_zero,smul_zero]
  · intro x hx
    apply hk x
    have hb : B.mulVec (U.mulVec x) = 0 := by rw [mulVec_mulVec,←hu,←mulVec_mulVec,hx,mulVec_zero]
    rw [show B = a • _ from rfl,smul_mulVec,smul_eq_zero] at hb
    intro i
    have hi := gram_kernel G _ (hb.resolve_left ha) i
    rw [mulVec_mulVec,hg,←mulVec_mulVec] at hi
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hT)
    rwa [mulVec_zero]
  · have hc : A.map (Int.castRingHom ℂ) = U⁻¹*(B*U) := by rw [←hu,←mul_assoc,nonsing_inv_mul _ hU,one_mul]
    rw [hc,charpoly_mul_comm,mul_assoc,mul_nonsing_inv _ hU,mul_one]
  · intro i j
    rw [show B = a • _ from rfl,Matrix.smul_apply,smul_eq_mul,norm_mul]
    refine (mul_le_mul hH (gram_bound G H hh i j) (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_
    push_cast
    linarith

end
end ZilberPink.Coordinates.Intrinsic
