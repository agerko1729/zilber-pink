import ZilberPink.HodgeHeight.Trace
import ZilberPink.PointBounds.Certificates
import ZilberPink.PointBounds.Comparison
import ZilberPink.PointBounds.Height

/-! # Hodge height from any projector of exact orbit rank -/

/-!
## Integral kernel projections in a polarization metric

The size of the test is measured in an orthonormal frame.
Its denominator is cleared in the original rational marking.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open Matrix
open private Intrinsic.conjugate_bound from ZilberPink.PointBounds.InvariantTests

noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]
local notation "M" => Matrix E E ℂ

omit [DecidableEq E] in
private theorem adjoint_product {H X Y X' Y' : M} (hx : H*X = X'ᴴ*H) (hy : H*Y = Y'ᴴ*H) :
    H*(X*Y) = (Y'*X')ᴴ*H := by
  rw [← mul_assoc, hx, mul_assoc, hy, conjTranspose_mul, mul_assoc]

private theorem project (F D U S : M) (hs : Sᴴ = S) (hu : IsUnit U.det)
    (hm : Uᴴ*U = Dᴴ*S) (hf : F*D = D⁻¹.transpose*F) :
    ∃ K : M, F*K = 0 ∧ (∀ x, F.mulVec x = 0 → K.mulVec x = x) ∧
      S*K = Kᴴ*S ∧ K*D = D*K ∧ ∀ i j, ‖(U*K*U⁻¹) i j‖ ≤ 1 := by
  let H := Uᴴ*U
  have he : Hᴴ = H := by simp [H]
  have hH : IsUnit H.det := by rw [show H = Uᴴ*U from rfl, det_mul, det_conjTranspose]; exact hu.star.mul hu
  have hD : IsUnit Dᴴ.det := by
    rw [show H = Dᴴ*S from hm, det_mul] at hH
    exact isUnit_of_mul_isUnit_left hH
  have hD' : H*D = Dᴴ*H := by
    have h : S*D = H := by rw [← hs, ← conjTranspose_conjTranspose D, ← conjTranspose_mul, ← hm, he]
    rw [← h, ← mul_assoc, ← hm, h]
  obtain ⟨K, hk, hker, hfix⟩ := Intrinsic.metric_projection F.mulVecLin.ker H U hu
    (fun x _ => ⟨rfl, by rw [he]⟩)
  have heF : F*K = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact hker x
  have fix (X : M) (hX : F*X = 0) : K*X = X := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [← mulVec_mulVec]
    apply hfix
    change F.mulVec (X.mulVec x) = 0
    rw [mulVec_mulVec, hX, zero_mulVec]
  have hKD : K*(D*K) = D*K := fix _ (by rw [← mul_assoc, hf, mul_assoc, heF, mul_zero])
  have hc : K*D = D*K := by
    apply ((isUnit_iff_isUnit_det _).mpr hH).mul_left_cancel
    calc
      H*(K*D) = (D*K)ᴴ*H := adjoint_product hk hD'
      _ = (K*(D*K))ᴴ*H := by rw [hKD]
      _ = H*(K*(D*K)) := by rw [adjoint_product hk (adjoint_product hD' hk), mul_assoc]
      _ = H*(D*K) := by rw [hKD]
  have hp : S*K = Kᴴ*S := by
    apply ((isUnit_iff_isUnit_det _).mpr hD).mul_left_cancel
    have ht : Kᴴ*Dᴴ = Dᴴ*Kᴴ := by rw [← conjTranspose_mul, ← hc, conjTranspose_mul]
    have h : H = Dᴴ*S := hm
    rw [← mul_assoc, ← h, hk, h, ← mul_assoc, ht, mul_assoc]
  exact ⟨K, heF, hfix, hp, hc, Intrinsic.conjugate_bound K U D S hu hm (fix K heF) hp hc⟩

/-- A short test in the polarization metric gives a polynomial bound for
the denominator of the kernel projector. The constants depend only on Q. -/
theorem kernel_projector (Q : Matrix E E ℚ) (hs : Q.transpose = Q)
    (hq : IsUnit (Q.map (algebraMap ℚ ℂ)).det) :
    ∃ C e : ℕ, ∀ (F D U : M), FixedSpan.Integral F → IsUnit U.det →
      Uᴴ*U = Dᴴ*Q.map (algebraMap ℚ ℂ) → F*D = D⁻¹.transpose*F →
      ∀ (N : ℕ), 1 ≤ N → (∀ i j, ‖(U⁻¹.transpose*F*U⁻¹) i j‖ ≤ N) →
        ∃ (K : M) (b : ℤ), F*K = 0 ∧ (∀ x, F.mulVec x = 0 → K.mulVec x = x) ∧
          K*D = D*K ∧ (∀ i j, ‖(U*K*U⁻¹) i j‖ ≤ 1) ∧
          b ≠ 0 ∧ b.natAbs ≤ C*N^e ∧ FixedSpan.Integral ((b:ℂ) • K) := by
  let S := Q.map (algebraMap ℚ ℂ)
  have hs' : Sᴴ = S := by
    ext i j
    change star (Q j i:ℂ) = (Q i j:ℂ)
    have he : Q j i = Q i j := congrArg (fun A => A i j) hs
    simp [he]
  have hQ : Q.det ≠ 0 := by
    intro h
    apply hq.ne_zero
    change ((algebraMap ℚ ℂ).mapMatrix Q).det = 0
    rw [← RingHom.map_det, h, map_zero]
  obtain ⟨a, ha, ha'⟩ := FixedSpan.clear (v := S⁻¹) (by
    have he : S⁻¹ = Q⁻¹.map (algebraMap ℚ ℂ) := by
      apply inv_eq_right_inv
      rw [show S = Q.map (algebraMap ℚ ℂ) from rfl, ← Matrix.map_mul,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ)]
      simp
    rw [he]
    exact fun i j => ⟨_, rfl⟩)
  obtain ⟨L, hL⟩ := exists_nat_ge ‖a*a‖
  obtain ⟨C, hC⟩ := Intrinsic.test_denominator (I := E) E
  let m := Fintype.card E
  let B := L+1
  refine ⟨C*(1+m*B^3)^m, 3*m, fun F D U hi hu hmetric hf N hn hb => ?_⟩
  obtain ⟨K, hk, hfix, hp, hc, hbound⟩ := project F D U S hs' hu hmetric hf
  have hL' : L ≤ B*N := (Nat.le_succ _).trans (le_mul_of_one_le_right' hn)
  have hN : N ≤ B*N := le_mul_of_one_le_left' (by unfold B; omega)
  obtain ⟨b, hb₀, hb₁, hb₂⟩ := hC S D U K S⁻¹.transpose D⁻¹.transpose U⁻¹.transpose F
    (U⁻¹.transpose*F*U⁻¹) hq hu (Intrinsic.dual_unit U hu) hmetric
    (Intrinsic.dual_metric S D U hmetric) hf (nonsing_inv_mul_cancel_right _ _ hu)
    hp hk hfix a a ha ha ha' (fun i j => ha' j i) hi (B*N)
    (hL.trans (Nat.cast_le.mpr hL')) (fun i j => (hb i j).trans (Nat.cast_le.mpr hN))
  refine ⟨K, b, hk, hfix, hc, hbound, hb₀, hb₁.trans ?_, hb₂⟩
  rw [mul_assoc C, pow_mul, ← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  calc
    _ ≤ N^3 + m*(B*N)^3 := Nat.add_le_add_right (one_le_pow₀ hn) _
    _ = _ := by ring

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## Recovering the tensors from directions that kill their span

The directions have to include a nonzero multiple of the grading.
Their common kernel can mix total weights. We first project onto this
kernel, then keep only the coordinates of the prescribed total weight.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open Matrix Tensor EndHodge Intrinsic
open scoped Kronecker
open private infinitesimal_eq from ZilberPink.HodgeHeight.Grading
open private integral_action residual from ZilberPink.PointBounds.InvariantTests
open private integral_mul from ZilberPink.PointBounds.TensorTests
open private clear_twist test_bound from ZilberPink.PointBounds.Comparison
noncomputable section
variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
local notation "W" => Word r m k
local notation "H" => Submodule.span ℂ (hodgeVectors w a B m k p)
local notation "q" => Q.map (algebraMap ℚ ℂ)

private theorem directions_kernel (hB : Polarized w a Q B) (A : Mat (r*r))
    (hi : FixedSpan.Integral A)
    (hg : ∃ c : ℂ, c ≠ 0 ∧ A.mulVec (pack (grade w a B)) = c • pack (grade w a B))
    (ha : ∀ x, ∀ v ∈ H, (diff m k (unpack (A.mulVec x))).mulVec v = 0)
    (z u : W → ℂ) (hu : u ∈ H) (hz : z ⬝ᵥ u = 1) :
    let F := vectorTest z u A
    FixedSpan.Integral F ∧ H ≤ F.mulVecLin.ker ∧
      ∀ x ∈ F.mulVecLin.ker, Balanced w a B x := by
  let F := vectorTest z u A
  have he (s) : residual z u (A.col s) = infinitesimal m k (A.col s) := by
    have h := ha (Pi.single s 1) u hu
    rw [mulVec_single_one, ← infinitesimal_eq] at h
    change (z ⬝ᵥ u) • _ - (z ⬝ᵥ (infinitesimal m k (A.col s)).mulVec u) • 1 = _
    simp only [h, hz, dotProduct_zero, one_smul, zero_smul, sub_zero]
  refine ⟨fun ⟨s, i⟩ j => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · change ∃ t : ℤ, (t:ℂ) = residual z u (A.col s) i j
    rw [he]
    exact integral_action (fun j => hi j s) i j
  · change F.mulVec x = 0
    funext ⟨s, i⟩
    change (residual z u (A.col s)).mulVec x i = 0
    rw [he, infinitesimal_eq, ←mulVec_single_one, ha _ x hx]
    rfl
  change F.mulVec x = 0 at hx
  have hp : probe z u x * A = 0 := by
    ext i s
    rw [← test_apply]
    exact congrFun hx (s, i)
  let y := pack (grade w a B)
  obtain ⟨c, hc, hg⟩ := hg
  have h := congrArg (fun T => T.mulVec y) hp
  dsimp only at h
  rw [←mulVec_mulVec, probe_apply, hz, one_smul, infinitesimal_eq, ha _ _ hu, dotProduct_zero,
    zero_smul, sub_zero, zero_mulVec, hg] at h
  change (diff m k ((unpackEquiv r) (c • pack (grade w a B)))).mulVec x = 0 at h
  rw [map_smul, show unpackEquiv r (pack (grade w a B)) = grade w a B from unpack_pack (grade w a B),
    map_smul, smul_mulVec] at h
  exact balanced_of_diff_pow (n:=1) hB.basis (by rw [pow_one]; exact (smul_eq_zero.mp h).resolve_left hc)

private theorem balanced_metric (hB : Polarized w a Q B) {T : Mat r}
    (he : Tᴴ*T = (q).transpose * torusOperator w a B Complex.I)
    (he' : Tᴴ*T = (torusOperator w a B Complex.I)ᴴ*q)
    {x : W → ℂ} (hx : Balanced w a B x) :
    let S := rho m k q
    let U := rho m k T
    S.mulVec x = (Uᴴ*U).mulVec x ∧ Sᴴ.mulVec x = (Uᴴ*U).mulVec x := by
  let D := torusOperator w a B Complex.I
  have hf := hx.weil_fixed hB.basis
  have hd : Dᴴ = D.transpose := by
    change (D.map (starRingEnd ℂ)).transpose = _
    rw [show D.map (starRingEnd ℂ) = D from torusOperator_conj hB _]
  have hq : (q)ᴴ = (q).transpose := by ext; simp
  have h : D.transpose * q * D = q := by
    unfold D
    rw [hB.torusOperator_pull Complex.I_ne_zero, ←mul_zpow]
    simp
  dsimp only
  rw [←rho_conjTranspose, ←rho_conjTranspose, ←rho_mul, hq]
  constructor
  · conv_lhs => rw [←h]
    rw [rho_mul, ←mulVec_mulVec, hf, he', hd]
  · rw [he, rho_mul, ←mulVec_mulVec, hf]

private def support (w p : ℤ) : Matrix W W ℂ :=
  diagonal (fun i => if w * degree i = p then 1 else 0)

private theorem support_comm (X : Mat r) :
    support w p * rho m k X = rho m k X * support w p := by
  ext i j
  rw [support, diagonal_mul, mul_diagonal]
  by_cases h : rho m k X i j = 0
  · simp [h]
  rw [degree_eq_of_rho_ne_zero h, mul_comm]

private theorem support_apply (x : W → ℂ) (i : W) :
    (support w p).mulVec x i = if w * degree i = p then x i else 0 := by
  simp [support, mulVec_diagonal]

private theorem restrict_projector (I : Type) [Fintype I] (F : Matrix I W ℂ)
    (hi : FixedSpan.Integral F) (hl : H ≤ F.mulVecLin.ker)
    (hb : ∀ x ∈ F.mulVecLin.ker, Balanced w a B x)
    (K : Matrix W W ℂ) (b : ℤ) (hk : rho m k q * K = Kᴴ * rho m k q)
    (hk₁ : ∀ x, K.mulVec x ∈ F.mulVecLin.ker) (hk₂ : ∀ x ∈ F.mulVecLin.ker, K.mulVec x = x)
    (hk₃ : FixedSpan.Integral ((b : ℂ) • K)) :
    ∃ R : Matrix W W ℂ, rho m k q * R = Rᴴ * rho m k q ∧
      (∀ x, R.mulVec x ∈ H) ∧ (∀ x ∈ H, R.mulVec x = x) ∧ FixedSpan.Integral ((b : ℂ) • R) := by
  let M : Matrix W W ℂ := support w p
  let S := rho m k q
  have hm : Mᴴ = M := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [M, support, conjTranspose_apply]
    · simp [M, support, conjTranspose_apply, h, Ne.symm h]
  have hmi : FixedSpan.Integral M := by
    intro i j
    by_cases h : i = j
    · subst j
      exact ⟨if w * degree i = p then 1 else 0, by simp [M, support]⟩
    · exact ⟨0, by simp [M, support, h]⟩
  have he : M * S = S * M := support_comm _
  have hfix : ∀ x ∈ H, M.mulVec x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => rw [mulVec_zero]
    | add _ _ _ _ hx hy => rw [mulVec_add, hx, hy]
    | smul _ _ _ hx => rw [mulVec_smul, hx]
    | mem x hx =>
      funext i
      rw [show M = support w p from rfl, support_apply]
      split
      · rfl
      · exact (not_ne_iff.mp (mt (hx.2.2 i) ‹_›)).symm
  have hs : F.mulVecLin.ker ≤ (H).comap M.mulVecLin := by
    rw [←integral_kernel_span hi (S:={x | IntegralVec x ∧ F.mulVec x = 0}) (fun _ => Iff.rfl)]
    apply Submodule.span_le.mpr
    rintro x ⟨hx, hF⟩
    change M.mulVec x ∈ H
    refine Submodule.subset_span ⟨hx.mulVec hmi, fun i h => ?_, fun i h => ?_⟩
    · rw [mulVec_mulVec, show rho m k B⁻¹ * M = M * rho m k B⁻¹ from (support_comm _).symm,
        ←mulVec_mulVec, show M = support w p from rfl, support_apply, hb x hF i h, ite_self]
    · by_contra hn
      exact h (by rw [show M = support w p from rfl, support_apply, if_neg hn])
  refine ⟨M*K*M, ?_, fun x => ?_, fun x hx => ?_, ?_⟩
  · change S * (M*K*M) = (M*K*M)ᴴ * S
    rw [conjTranspose_mul, conjTranspose_mul, hm, ←mul_assoc S, ←mul_assoc S, ←he,
      mul_assoc M S, show S*K = Kᴴ*S from hk]
    simp only [mul_assoc, he]
  · rw [←mulVec_mulVec, ←mulVec_mulVec]
    exact hs (hk₁ _)
  · rw [←mulVec_mulVec, ←mulVec_mulVec, hfix x hx, hk₂ _ (hl hx), hfix x hx]
  rw [←Matrix.smul_mul, ←Matrix.mul_smul]
  exact integral_mul (integral_mul hmi hk₃) hmi

/-- An integral operator on endomorphisms produces directions killing
the weight-`p` tensor span. Its size is measured in normalized coordinates. -/
theorem directions_projector (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C : ℕ, ∀ {w a B} (_hB : Polarized w a Q B) (p : ℤ) (T : Mat r), IsUnit T.det →
      Tᴴ*T = (Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I →
      Tᴴ*T = (torusOperator w a B Complex.I)ᴴ * Q.map (algebraMap ℚ ℂ) →
      (action T)ᴴ * action T = (action (torusOperator w a B Complex.I))ᴴ * (form Q).map (algebraMap ℚ ℂ) →
      ∀ (A : Mat (r*r)), FixedSpan.Integral A →
      (∃ c : ℂ, c ≠ 0 ∧ A.mulVec (pack (grade w a B)) = c • pack (grade w a B)) →
      (∀ x, ∀ v ∈ Submodule.span ℂ (hodgeVectors w a B m k p),
        (diff m k (unpack (A.mulVec x))).mulVec v = 0) →
      A * action (torusOperator w a B Complex.I) = action (torusOperator w a B Complex.I) * A →
      ∀ d : ℕ, 1 ≤ d → (∀ i j, ‖(action T * A * (action T)⁻¹) i j‖ ≤ d) →
      let S := rho m k (Q.map (algebraMap ℚ ℂ))
      let J₀ := Submodule.span ℂ (hodgeVectors w a B m k p)
      ∃ (K : Matrix (Word r m k) (Word r m k) ℂ) (b : ℤ),
        S*K = Kᴴ*S ∧ (∀ x, K.mulVec x ∈ J₀) ∧ (∀ x ∈ J₀, K.mulVec x = x) ∧
        b ≠ 0 ∧ b.natAbs ≤ C*d^(3*Fintype.card (Word r m k)) ∧
        FixedSpan.Integral ((b:ℂ) • K) := by
  by_cases hq : Q.det = 0
  · exact ⟨0, fun {_ _ _} hB => (hB.nondegenerate hq).elim⟩
  let J := Word r m k
  let I := Fin (r*r) × J
  let ρ := rho (r:=r) m k
  let S := ρ (Q.map (algebraMap ℚ ℂ))
  let S' := (form Q).map (algebraMap ℚ ℂ)
  let R := S'⁻¹.transpose ⊗ₖ S
  obtain ⟨u, v, hu, hv, hu', hv'⟩ := clear_twist Q m k hq
  obtain ⟨C, hC⟩ := test_denominator (I:=I) J
  obtain ⟨M, hM⟩ := test_bound r m k
  obtain ⟨L, hL⟩ := exists_nat_ge ‖u*v‖
  let N := max M L
  let c := C*(1+Fintype.card I*N^3)^(Fintype.card J)
  refine ⟨max 1 c, ?_⟩
  intro w a B hB p T ht he he' he'' A hi hga haa hA d hd'' hb
  let J₀ := Submodule.span ℂ (hodgeVectors w a B m k p)
  by_cases hn : ∃ y ∈ hodgeVectors w a B m k p, y ≠ 0
  swap
  · push Not at hn
    have h : J₀ ≤ ⊥ := Submodule.span_le.mpr hn
    refine ⟨0, 1, by simp, by simp, fun x hx => ?_, one_ne_zero, ?_, ?_⟩
    · rw [zero_mulVec]
      exact (show x = 0 from h hx).symm
    · exact one_le_mul (le_max_left _ _) (one_le_pow₀ hd'')
    · exact fun _ _ => ⟨0, by simp⟩
  obtain ⟨y, hy, hy'⟩ := hn
  let W₀ := torusOperator w a B Complex.I
  let D := ρ W₀
  let U := ρ T
  let D' := action W₀
  let U' := action T
  have hw : IsUnit W₀.det := isUnit_iff_ne_zero.mpr (torus_invertible w a B hB.basis
    (torusOperator_mem w a B hB.basis Complex.I_ne_zero))
  have hS : IsUnit S.det := (isUnit_iff_isUnit_det _).mp
    (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr hB.form_unit))
  have hU : IsUnit U.det := (isUnit_iff_isUnit_det _).mp
    (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr ht))
  have hU' : IsUnit U'.det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  have h₁ : Uᴴ*U = Dᴴ*S := by
    unfold U D S ρ W₀
    rw [←rho_conjTranspose, ←rho_mul, he', rho_mul, rho_conjTranspose]
  let V := U'⁻¹.transpose ⊗ₖ U
  let E₀ := D'⁻¹.transpose ⊗ₖ D
  have hV : IsUnit V.det := kronecker_unit _ _ (dual_unit _ hU') hU
  have h₂ : Vᴴ*V = E₀ᴴ*R := by
    simp only [V, E₀, R, conjTranspose_kronecker, ←mul_kronecker_mul, h₁, dual_metric S' D' U' he'']
  obtain ⟨l, z, hz, hzd, hzu, hyu⟩ := vector_normal hB hy hy' ht he
  let t := U.mulVec (l • y)
  let A' := U'*A*U'⁻¹
  let F := vectorTest z (l • y) A
  let G := vectorTest (star t) t A'
  have hA' : A'*U' = U'*A := nonsing_inv_mul_cancel_right _ _ hU'
  have hf : F*D = E₀*F := by
    have h := test_change z z (l • y) A A W₀ hw hzd hA
    rw [mulVec_smul, hy.2.1.weil_fixed hB.basis] at h
    exact h
  have hg : G*U = V*F := test_change z (star t) (l • y) A A' T ht hzu hA'
  obtain ⟨hF, hsub, hker⟩ := directions_kernel hB A hi hga haa z (l • y)
    (J₀.smul_mem l (Submodule.subset_span hy)) hz
  obtain ⟨K, hk, hkl, hkf⟩ := metric_projection F.mulVecLin.ker S U hU
    (fun x hx => balanced_metric hB he he' (hker x hx))
  have hfk : F*K = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [←mulVec_mulVec, zero_mulVec]
    exact hkl x
  have hu₀ : ‖u*v‖ ≤ (N*d:ℕ) := hL.trans (Nat.cast_le.mpr
    ((le_max_right M L).trans (le_mul_of_one_le_right' hd'')))
  have hG (i j) : ‖G i j‖ ≤ (N*d:ℕ) :=
    (hM t A' d hyu hb i j).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (le_max_left _ _)))
  obtain ⟨b, hb₀, hb₁, hb₂⟩ := hC S D U K R E₀ V F G hS hU hV h₁ h₂ hf hg hk hfk
    (fun x hx => hkf x hx) u v hu hv hu' hv' hF _ hu₀ hG
  obtain ⟨K', hp₁, hp₂, hp₃, hp₄⟩ := restrict_projector I F hF hsub hker K b hk hkl hkf hb₂
  refine ⟨K', b, hp₁, hp₂, hp₃, hb₀, hb₁.trans ?_, hp₄⟩
  refine le_trans ?_ (Nat.mul_le_mul_right _ (le_max_right 1 c))
  rw [show c = C*(1+Fintype.card I*N^3)^(Fintype.card J) from rfl, mul_assoc, pow_mul, ←mul_pow]
  apply Nat.mul_le_mul_left
  refine Nat.pow_le_pow_left ?_ _
  calc
    _ ≤ d^3 + Fintype.card I * (N*d)^3 :=
      Nat.add_le_add_right (one_le_pow₀ hd'') _
    _ = _ := by ring

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## A projector for tensors from an exact rank certificate

The trace pairing first isolates the directions killing the
integral Hodge vectors. Their common kernel in tensor space
recovers the Hodge span after imposing total weight.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open Matrix EndHodge GradingProjector Tensor
open private integral_mul from ZilberPink.PointBounds.TensorTests
noncomputable section
variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

private theorem conjugate_product (U A K : Mat (r*r)) (hU : IsUnit U.det)
    (ha : ∀ i j, ‖(U*A*U⁻¹) i j‖ ≤ 1) (hk : ∀ i j, ‖(U*K*U⁻¹) i j‖ ≤ 1)
    (d b : ℤ) (i j) :
    ‖(U * (((d:ℂ) • A) * ((b:ℂ) • K)) * U⁻¹) i j‖ ≤ (r*r*d.natAbs*b.natAbs : ℕ) := by
  have he : U*(A*K)*U⁻¹ = (U*A*U⁻¹)*(U*K*U⁻¹) := by
    simp only [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU]
  rw [smul_mul_smul_comm, Matrix.mul_smul, Matrix.smul_mul, he, Matrix.smul_apply, smul_eq_mul,
    norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
    ←Int.cast_abs, ←Int.cast_abs, ←Nat.cast_natAbs, ←Nat.cast_natAbs, Matrix.mul_apply]
  have h : ‖∑ t, (U*A*U⁻¹) i t * (U*K*U⁻¹) t j‖ ≤ ∑ _t : Fin (r*r), (1:ℝ) := by
    apply norm_sum_le_of_le
    intro t _
    rw [norm_mul]
    exact mul_le_one₀ (ha i t) (norm_nonneg _) (hk t j)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  simp [mul_assoc, mul_comm, mul_left_comm]

private theorem killed_directions (hB : Polarized w a Q B) {L : Submodule ℂ (Mat r)}
    (hg : grade w a B ∈ L) (P : Projector (form Q) (subspace L)) (d : ℤ) (hd : d ≠ 0)
    (F K : Mat (r*r))
    (hh : ∀ x, F.mulVec x = 0 ↔ ∀ v ∈ Submodule.span ℂ (hodgeVectors w a B m k p),
        (diff m k (unpack (((d:ℂ) • P.val).mulVec x))).mulVec v = 0)
    (hk : F*K = 0) (hfix : ∀ x, F.mulVec x = 0 → K.mulVec x = x) (b : ℤ) (hb : b ≠ 0) :
    let A := ((d:ℂ) • P.val) * ((b:ℂ) • K)
    (∃ c : ℂ, c ≠ 0 ∧ A.mulVec (pack (grade w a B)) = c • pack (grade w a B)) ∧
    (∀ x, ∀ v ∈ Submodule.span ℂ (hodgeVectors w a B m k p), (diff m k (unpack (A.mulVec x))).mulVec v = 0) := by
  let y := pack (grade w a B)
  have hp : P.val.mulVec y = y := P.fixes _ (by rwa [mem_subspace, show unpack y = _ from unpack_pack _])
  have he : unpack (((d:ℂ) • P.val).mulVec y) = (d:ℂ) • grade w a B := by
    rw [smul_mulVec, hp]
    change unpackEquiv r ((d:ℂ) • y) = _
    rw [map_smul, show unpackEquiv r y = _ from unpack_pack (grade w a B)]
  have h : F.mulVec y = 0 := (hh y).mpr (by
    rw [he, map_smul]
    intro v hv
    rw [smul_mulVec]
    have ht : Submodule.span ℂ (hodgeVectors w a B m k p) ≤ (diff m k (grade w a B)).mulVecLin.ker :=
      Submodule.span_le.mpr fun v hv => diff_grade_zero hB.basis hv.2.1
    rw [show (diff m k (grade w a B)).mulVec v = 0 from ht hv, smul_zero])
  refine ⟨⟨(b:ℂ)*d, mul_ne_zero (by exact_mod_cast hb) (by exact_mod_cast hd), ?_⟩, fun x => ?_⟩
  · rw [←mulVec_mulVec, smul_mulVec, smul_mulVec, hfix _ h, mulVec_smul, hp, smul_smul, mul_comm (d:ℂ) (b:ℂ)]
  rw [←mulVec_mulVec]
  exact (hh _).mp (by rw [mulVec_mulVec, Matrix.mul_smul, hk, smul_zero, zero_mulVec])

/-- The certificate need only match the flag rank. Its space need not
coincide with the point Lie algebra. -/
theorem tensor_projector_of_rank (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C e : ℕ,
    ∀ {w a B} (hB : Polarized w a Q B) (L : Submodule ℂ (Mat r)),
      RationalSpace L → GradingLie.Closed L → grade w a B ∈ L →
      Filtered.rank (parabolicSpace a B) L ≤
        Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) →
      ∀ (P : Projector (form Q) (subspace L)) (d : ℤ), d ≠ 0 → FixedSpan.Integral ((d:ℂ) • P.val) → ∀ p : ℤ,
      let S := rho m k (Q.map (algebraMap ℚ ℂ))
      let H := Submodule.span ℂ (hodgeVectors w a B m k p)
      ∃ (K : Matrix (Word r m k) (Word r m k) ℂ) (b : ℤ),
        S*K = Kᴴ*S ∧ (∀ x, K.mulVec x ∈ H) ∧ (∀ x ∈ H, K.mulVec x = x) ∧
        b ≠ 0 ∧ b.natAbs ≤ C*(d.natAbs^e)^(3*Fintype.card (Word r m k)) ∧
        FixedSpan.Integral ((b:ℂ) • K) := by
  by_cases h : ∃ (w : ℤ) (a : Fin r → ℤ) (B : Mat r), Polarized w a Q B
  swap
  · exact ⟨0, 0, fun {w a B} hB => (h ⟨w, a, B, hB⟩).elim⟩
  obtain ⟨_, _, _, h₀⟩ := h
  obtain ⟨C, hC⟩ := trace_frame Q m k
  obtain ⟨M, e, hM⟩ := kernel_projector (form Q) (form_transpose h₀) (EndHodge.polarized h₀).form_unit
  obtain ⟨K, hK⟩ := directions_projector Q m k
  let t := 3*Fintype.card (Word r m k)
  let G := 1+r*r*M*(1+C)^e
  refine ⟨K*G^t, 1+2*e, fun {w a B} hB L hL hc hg hr P d hd hi p => ?_⟩
  obtain ⟨T, ht, he, he', he''⟩ := Intrinsic.frame hB
  let D := action (torusOperator w a B Complex.I)
  let U := action T
  have hU : IsUnit U.det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  obtain ⟨hPD, hPU⟩ := cert_normal hB hL hc hg P ht he''
  obtain ⟨F, hF, hh, hFD, hFU⟩ := hC hB L hL hc hg hr P d hi p T ht he he' he''
  let n := d.natAbs
  have hn : 1 ≤ n := Int.natAbs_pos.mpr hd
  obtain ⟨R, b, hR, hfix, hRD, hRU, hb, hb₁, hb₂⟩ :=
    hM F D U hF hU he'' hFD ((1+C)*n^2) (one_le_mul (by omega) (one_le_pow₀ hn))
      (fun i j => (hFU i j).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))))
  let A := ((d:ℂ) • P.val) * ((b:ℂ) • R)
  have hAD : A*D = D*A := by
    change P.val * D = D * P.val at hPD
    simp only [A, smul_mul_smul_comm, Matrix.smul_mul, Matrix.mul_smul]
    rw [mul_assoc, hRD, ←mul_assoc, hPD, mul_assoc]
  obtain ⟨hgrade, hkill⟩ := killed_directions hB hg P d hd F R hh hR hfix b hb
  have hs : r*r*n*b.natAbs ≤ G*n^(1+2*e) := by
    calc
      _ ≤ r*r*n*(M*((1+C)*n^2)^e) := Nat.mul_le_mul_left _ hb₁
      _ = (r*r*M*(1+C)^e)*n^(1+2*e) := by rw [mul_pow, pow_add, pow_one, pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  obtain ⟨J, u, hJ₁, hJ₂, hJ₃, hu, hs', hJ₄⟩ := hK hB p T ht he he' he'' A (integral_mul hi hb₂)
    hgrade hkill hAD (G*n^(1+2*e)) (one_le_mul (by unfold G; omega) (one_le_pow₀ hn))
    (fun i j => (conjugate_product U P.val R hU hPU hRU d b i j).trans (Nat.cast_le.mpr hs))
  rw [mul_pow, ←mul_assoc] at hs'
  exact ⟨J, u, hJ₁, hJ₂, hJ₃, hu, hs', hJ₄⟩

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## Intrinsic height from any exact orbit rank certificate

The clearing integer for an auxiliary projector suffices.
There is no boundedness assumption on the Hodge metric.
-/

namespace ZilberPink.Coordinates.RationalAdvance
open Matrix Tensor EndHodge GradingProjector
open private integral_of_span pairBound_of_span length_exponent from ZilberPink.PointBounds.Comparison
open private path_rank_transport from ZilberPink.PointBounds.Certificates
noncomputable section
variable {r : ℕ}

private theorem pairBound_of_rank (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C e : ℕ,
    ∀ {w a B} (hB : Polarized w a Q B) (L : Submodule ℂ (Mat r)),
      RationalSpace L → GradingLie.Closed L → grade w a B ∈ L →
      Filtered.rank (parabolicSpace a B) L ≤
        Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) →
      ∀ (P : Projector (form Q) (subspace L)) (d : ℤ), d ≠ 0 → FixedSpan.Integral ((d:ℂ) • P.val) → ∀ p : ℤ,
      PairBound Q (hodgeVectors w a B m k p) (C*d.natAbs^e) := by
  let J := Word r m k
  let n := Fintype.card J
  let S := rho m k (Q.map (algebraMap ℚ ℂ))
  by_cases hS : S.det = 0
  · refine ⟨0, 0, fun {_ _ _} hB => ?_⟩
    have hs : IsUnit S.det := (isUnit_iff_isUnit_det _).mp
      (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr hB.form_unit))
    exact (hs.ne_zero hS).elim
  obtain ⟨q, hq, R, hR⟩ := Intrinsic.integral_polarization Q m k
  obtain ⟨C, hc⟩ := ShortBasis.spanning S hS q hq R hR
  obtain ⟨A, e, ha⟩ := QuadraticLie.tensor_projector_of_rank Q m k
  refine ⟨C*A^(4*n)+1, e*(6*n^2), ?_⟩
  intro w a B hB G hr hg hδ hrg P d hd hi p
  let H := Submodule.span ℂ (hodgeVectors w a B m k p)
  obtain ⟨K, b, hk, hl, hf, hb, hba, hbk⟩ := ha hB G hr hg hδ hrg P d hd hi p
  choose L hL using hbk
  obtain ⟨T, ht, he, he', _⟩ := Intrinsic.frame hB
  let U := rho m k T
  have hu : IsUnit U.det := (isUnit_iff_isUnit_det _).mp
    (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr ht))
  have hx := hc H U hu.ne_zero (fun x hx => (Intrinsic.tensor_metric hB he he' x hx).1)
    K hk hl hf b hb L (Matrix.ext hL)
  refine pairBound_of_span Q ?_ hx ?_
  · rintro x ⟨z, rfl, hz, _⟩
    exact integral_of_span hB.basis hz (fun i => ⟨z i, rfl⟩)
  rintro x ⟨z, hz, _, hh⟩
  have hi' : IntegralVec x := fun i => ⟨z i, congrFun hz i⟩
  rw [hi'.real] at hh
  apply hh.trans
  rw [←Nat.cast_pow, pow_mul d.natAbs]
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _)).trans
    (length_exponent C A (d.natAbs^e) n))

theorem length_of_rank (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C e : ℕ,
    ∀ {B} (hB : Polarized w a Q B) (L : Submodule ℂ (Mat r)),
      RationalSpace L → GradingLie.Closed L → grade w a B ∈ L →
      Filtered.rank (parabolicSpace a B) L ≤
        Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) →
      ∀ (P : Projector (form Q) (subspace L)) (d : ℤ), d ≠ 0 → FixedSpan.Integral ((d:ℂ) • P.val) →
      LengthBound w a Q B (C*d.natAbs^e) := by
  let f := basisFormats r (MatrixWords.characterDegree w a)
  choose C e h using fun j => pairBound_of_rank Q f.1 j
  let s := Finset.range (f.2+1)
  let M := max 2 (s.sup C)
  refine ⟨M, s.sup e, fun {B} hB G hr hg hδ hrg P d hd hi => ?_⟩
  have hn : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
  refine ⟨(le_max_left _ _).trans (le_mul_of_one_le_right' (one_le_pow₀ hn)), fun j hj p => ?_⟩
  have hj' : j ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (h j hB G hr hg hδ hrg P d hd hi p).mono (Nat.mul_le_mul
    ((Finset.le_sup hj').trans (le_max_right _ _)) (Nat.pow_le_pow_right hn (Finset.le_sup hj')))

variable {M : ModelObj} (V : Variation M.M r)

/-- One point of maximal group dimension suffices. The rational
space supplying the projector may depend on the point. -/
theorem intrinsicHeight_of_exact_cert :
    ∃ C e : ℕ, ∀ {Z : Subvariety M.X} {y : M.X}, y ∈ (Z : Set M.X) → V.dimPointLie y = V.data.g Z →
      ∀ {N : ℕ}, Cert V y N (V.pointOrbitRank y) → V.intrinsicHeight Z ≤ C*N^e := by
  letI := M.M.pathConnected_points
  let x : M.X := Classical.choice inferInstance
  obtain ⟨C, e, h⟩ := length_of_rank V.weight V.label (V.Q x)
  refine ⟨C, e, fun {Z y} hy hm {N} hN => ?_⟩
  let γ := PathConnectedSpace.somePath (M.M.point y) (M.M.point x)
  obtain ⟨R, P, hr, hc, hg, ha, d, hd, hn, hp⟩ := path_cert V γ hN
  let B := (V.transportedFrame γ).val
  let u := V.transportChange γ
  have hB := V.polarized_transportedFrame γ
  let G := rational_pointGroup V.weight V.label B hB.basis
  have hu : (V.pointLieSpace y).map (sandwich u.l u.v) ≤ lieSpace G := by
    have he : u.act '' V.markedGroup y y = pointGroup V.weight V.label B :=
      (V.pointGroup_transportedFrame γ).symm
    rintro _ ⟨X, hX, rfl⟩
    exact u.maps_lie (Set.image_subset_iff.mp he.le) hX
  have ht : V.pointOrbitRank y ≤ Filtered.rank (parabolicSpace V.label B) (lieSpace G) :=
    (path_rank_transport V γ (V.pointLieSpace y)).ge.trans (Filtered.rank_mono _ hu)
  have hl := h hB R hr hc hg (ha.trans ht) P d hd hp
  have hZ := V.intrinsicHeight_le Z ((V.intrinsicBound_transport_iff M.smooth hy hm u
    (V.transportChange_integral γ) (V.transportChange_isometry γ) _).mpr hl)
  exact hZ.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn e))

/-- Any exact-rank clearing integer bounds the least integer
clearing the full point Lie projector, with polynomial cost. -/
theorem lieDenominator_of_exact_cert :
    ∃ C e : ℕ, ∀ {Z : Subvariety M.X} {y : M.X}, y ∈ (Z : Set M.X) → V.dimPointLie y = V.data.g Z →
      ∀ {N : ℕ}, Cert V y N (V.pointOrbitRank y) → lieDenominator V Z ≤ C*N^e := by
  obtain ⟨C, e, h⟩ := intrinsicHeight_of_exact_cert (M := M) V
  obtain ⟨A, hA⟩ := lieDenominator_le_intrinsicHeight (B := M) V
  let k := 9*(r*r)
  refine ⟨A*C^k, e*k, fun {Z y} hy hg {N} hN => ?_⟩
  calc
    _ ≤ A*(V.intrinsicHeight Z)^k := hA Z
    _ ≤ A*(C*N^e)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h hy hg hN) _)
    _ = _ := by rw [mul_pow, pow_mul N e k, mul_assoc]

end
end ZilberPink.Coordinates.RationalAdvance
