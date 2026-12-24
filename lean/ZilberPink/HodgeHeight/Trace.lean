import ZilberPink.HodgeHeight.Grading
import ZilberPink.DriftLieProjection
import ZilberPink.PointBounds.Character
import ZilberPink.PointBounds.InvariantTests

/-! # Trace pairings on invariant spaces of Hodge tensors -/

/-!
## Trace on a rational invariant subspace

Take the Gram matrix of the restricted actions in an orthonormal
frame. Its entries are traces computed in the saturated integral
lattice. This avoids estimating a change of basis in that lattice.
-/

namespace ZilberPink.Coordinates.QuadraticLie
open Matrix Set Intrinsic
open private integral_mul from ZilberPink.PointBounds.TensorTests
open private embedding from ZilberPink.HodgeHeight.Grading
open private conjugate_bound from ZilberPink.PointBounds.InvariantTests
noncomputable section

private theorem integral_real {I J : Type} {A : Matrix I J ℂ} (h : FixedSpan.Integral A) :
    A.map (starRingEnd ℂ) = A := by
  ext i j
  obtain ⟨c, hc⟩ := h i j
  simp [←hc]

private theorem entry_mul {I J K : Type} [Fintype J] {A : Matrix I J ℂ} {B : Matrix J K ℂ}
    {a b : ℝ} (ha : 0 ≤ a) (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j) :
    ‖(A*B) i j‖ ≤ Fintype.card J * (a*b) := by
  rw [mul_apply]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ : J, a*b := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha
    _ = _ := by simp

variable {E J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- Matrix trace on the invariant space computed with an integral retraction. -/
private theorem restricted_trace (H : Submodule ℂ (J → ℂ))
    (hH : ∀ σ : ℂ ≃+* ℂ, ∀ v ∈ H, σ ∘ v ∈ H)
    (P Z : Matrix J J ℂ) (hl : ∀ v, P.mulVec v ∈ H) (hf : ∀ v ∈ H, P.mulVec v = v)
    (hz : ∀ v ∈ H, Z.mulVec v ∈ H) (hr : Z.map (starRingEnd ℂ) = Z)
    {c : ℂ} (hi : FixedSpan.Integral (c • Z)) :
    star ((Z*P).trace) = (Z*P).trace ∧ ∃ t : ℤ, (t:ℂ) = c*(Z*P).trace := by
  obtain ⟨s, A, L, hL, hA⟩ := embedding H hH
  let V := A.map (Int.castRingHom ℂ)
  let R := L.map (Int.castRingHom ℂ)
  have he : R*V = 1 := by unfold R V; rw [←Matrix.map_mul, hL]; simp
  have hp : V*R*P = P := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    obtain ⟨y, hy⟩ : P.mulVec x ∈ V.mulVecLin.range := hA.ge (hl x)
    change V.mulVec y = P.mulVec x at hy
    rw [←mulVec_mulVec, ←hy, mulVec_mulVec, Matrix.mul_assoc, he, Matrix.mul_one]
  have hv : P*(Z*V)=Z*V := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [←mulVec_mulVec, ←mulVec_mulVec]
    exact hf _ (hz _ (hA.le ⟨x, rfl⟩))
  have ht : (Z*P).trace = (R*(Z*V)).trace := by
    rw [←hp, Matrix.mul_assoc V R P, ←Matrix.mul_assoc Z V, Matrix.trace_mul_comm, Matrix.mul_assoc, hv]
  have hR : FixedSpan.Integral R := fun i j => ⟨L i j, rfl⟩
  have hV : FixedSpan.Integral V := fun i j => ⟨A i j, rfl⟩
  have hh : (R*(Z*V)).map (starRingEnd ℂ) = R*(Z*V) := by
    rw [Matrix.map_mul, Matrix.map_mul, integral_real hR, hr, integral_real hV]
  rw [ht]
  constructor
  · change (starRingEnd ℂ) (∑ i, (R*(Z*V)) i i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => congrFun (congrFun hh i) i
  have hb := integral_mul hR (integral_mul hi hV)
  rw [Matrix.smul_mul, Matrix.mul_smul] at hb
  rw [←smul_eq_mul, ← Matrix.trace_smul]
  exact (Int.castRingHom ℂ).range.sum_mem (fun i _ => hb i i)

private theorem gram_trace (H : Submodule ℂ (J → ℂ)) (S U P X Y : Matrix J J ℂ)
    (hU : IsUnit U.det) (hS : IsUnit S.det) (hX : Xᴴ = X.transpose)
    (hm : ∀ v ∈ H, (Uᴴ*U).mulVec v = S.mulVec v)
    (hp : Uᴴ*U*P = Pᴴ*(Uᴴ*U)) (hl : ∀ v, P.mulVec v ∈ H) (hf : ∀ v ∈ H, P.mulVec v = v)
    (hy : ∀ v ∈ H, Y.mulVec v ∈ H) (hx : ∀ v ∈ H, (S⁻¹*X.transpose*S).mulVec v ∈ H) :
    ((U*X*P*U⁻¹)ᴴ*(U*Y*P*U⁻¹)).trace = (S⁻¹*X.transpose*S*Y*P).trace := by
  let Z := S⁻¹*X.transpose*S*Y*P
  have hz (v) : Z.mulVec v ∈ H := by
    change (S⁻¹*X.transpose*S*Y*P).mulVec v ∈ H
    rw [←mulVec_mulVec, ←mulVec_mulVec]
    exact hx _ (hy _ (hl v))
  have hpz : P*Z = Z := Matrix.ext_iff_mulVec.mpr fun v => by rw [←mulVec_mulVec, hf _ (hz v)]
  have hmetric (A : Matrix J J ℂ) (ha : ∀ v, A.mulVec v ∈ H) : (Uᴴ*U)*A = S*A :=
    Matrix.ext_iff_mulVec.mpr fun v => by rw [←mulVec_mulVec, hm _ (ha v), mulVec_mulVec]
  have hY : (Uᴴ*U)*(Y*P) = S*(Y*P) :=
    hmetric _ (fun v => by rw [←mulVec_mulVec]; exact hy _ (hl v))
  have hZ : Xᴴ * ((Uᴴ*U)*(Y*P)) = (Uᴴ*U)*Z := by
    rw [hX, hY, hmetric Z hz]
    simp only [Z, ←mul_assoc, mul_nonsing_inv _ hS, one_mul]
  have he : (U*X*P)ᴴ*(U*Y*P) = (Uᴴ*U)*Z := by
    rw [conjTranspose_mul, conjTranspose_mul]
    rw [show Pᴴ*(Xᴴ*Uᴴ)*(U*Y*P) = Pᴴ*(Xᴴ*((Uᴴ*U)*(Y*P))) by simp only [mul_assoc],
      hZ, ←mul_assoc, ←hp, mul_assoc, hpz]
  have h' : (U*X*P*U⁻¹)ᴴ*(U*Y*P*U⁻¹) = U*Z*U⁻¹ := by
    rw [conjTranspose_mul, ←mul_assoc, mul_assoc U⁻¹ᴴ, he]
    simp only [←mul_assoc, ←conjTranspose_mul, mul_nonsing_inv _ hU, conjTranspose_one, one_mul]
  rw [h', trace_mul_comm, ←mul_assoc, nonsing_inv_mul _ hU, one_mul]

omit [DecidableEq J] in
private theorem flat_trace (A B : Matrix J J ℂ) :
    star (Stack.flatten A) ⬝ᵥ Stack.flatten B = (Aᴴ*B).trace := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

variable [Fintype E] [DecidableEq E]

omit [DecidableEq J] in
/-- The frame can be complex. Reality of the Gram matrix is what
allows a transpose on the left in place of a conjugate transpose. -/
private theorem gram_twist (M : Matrix (J×J) E ℂ) (T : Matrix E E ℂ)
    (hr : (Mᴴ*M).transpose = Mᴴ*M) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i j, ‖(M*T) i j‖ ≤ Fintype.card J * L) (i j) :
    ‖(T.transpose * (Mᴴ*M) * T) i j‖ ≤ (Fintype.card J:ℝ)^6*L^2 := by
  let n : ℝ := Fintype.card J
  let B := M*T
  let A := Mᴴ.transpose*T
  have ha : Aᴴ*A = Bᴴ*B := by
    have he : Mᴴ.transposeᴴ = M.transpose := by ext; simp
    simp only [A, B, conjTranspose_mul, he, Matrix.mul_assoc]
    rw [←Matrix.mul_assoc M.transpose, ←Matrix.transpose_mul, hr, Matrix.mul_assoc]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have size (D : Matrix (J×J) E ℂ) (hd : Dᴴ*D = Bᴴ*B) (i j) : ‖D i j‖ ≤ n^2*L := by
    have he : ∑ k, ‖D k j‖^2 = ∑ k, ‖B k j‖^2 := by
      have ht := (Intrinsic.gram_size D (Pi.single j 1)).symm
      rw [hd, Intrinsic.gram_size, mulVec_single_one, mulVec_single_one] at ht
      exact ht
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ ∑ k, ‖D k j‖^2 := Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      _ = ∑ k, ‖B k j‖^2 := he
      _ ≤ ∑ _ : J×J, (n*L)^2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h k j) 2
      _ = _ := by simp [n]; ring
  have he : T.transpose * (Mᴴ*M) * T = A.transpose * B := by
    simp only [A, B, Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [he]
  refine (entry_mul (A := A.transpose) (B := B) (by positivity : 0 ≤ n^2*L)
    (fun u v => size A ha v u) (size B rfl) i j).trans_eq ?_
  simp only [Fintype.card_prod, Nat.cast_mul, n]
  ring

/-- Trace contracts two actions restricted to the subspace. The integral
test vanishes precisely on the directions killing that subspace. -/
theorem trace_test (X : (E → ℂ) →ₗ[ℂ] Matrix J J ℂ) (H : Submodule ℂ (J → ℂ))
    (S U : Matrix J J ℂ) (D T : Matrix E E ℂ) (c : ℂ) (L : ℝ)
    (hc : c ≠ 0) (hL : 0 ≤ L) (hD : IsUnit D.det) (hU : IsUnit U.det) (hS : IsUnit S.det)
    (hR : S.map (starRingEnd ℂ) = S) (hH : ∀ σ : ℂ ≃+* ℂ, ∀ v ∈ H, σ ∘ v ∈ H)
    (hm : ∀ v ∈ H, (Uᴴ*U).mulVec v = S.mulVec v)
    (hi : ∀ i, FixedSpan.Integral (X (Pi.single i 1)))
    (hj : ∀ i, FixedSpan.Integral (c • (S⁻¹ * (X (Pi.single i 1)).transpose * S)))
    (hx : ∀ x, ∀ v ∈ H, (X x).mulVec v ∈ H)
    (hy : ∀ i, ∀ v ∈ H, (S⁻¹ * (X (Pi.single i 1)).transpose * S).mulVec v ∈ H)
    (he : ∀ x, ∀ v ∈ H, (X (D.mulVec x)).mulVec v = (X x).mulVec v)
    (hb : ∀ i j k, ‖(U * X (T⁻¹.col i) * U⁻¹) j k‖ ≤ L) :
    ∃ F : Matrix E E ℂ, FixedSpan.Integral F ∧
      (∀ x, F.mulVec x = 0 ↔ ∀ v ∈ H, (X x).mulVec v = 0) ∧
      F*D = D⁻¹.transpose*F ∧ ∀ i j, ‖(T⁻¹.transpose*F*T⁻¹) i j‖ ≤ ‖c‖*(Fintype.card J:ℝ)^6*L^2 := by
  obtain ⟨P, hp, hl, hf⟩ := Intrinsic.metric_projection H (Uᴴ*U) U hU
    (fun _ _ => ⟨rfl, by rw [conjTranspose_mul, conjTranspose_conjTranspose]⟩)
  let W : (E → ℂ) →ₗ[ℂ] Matrix J J ℂ :=
    { toFun := fun x => U * X x * P * U⁻¹
      map_add' := fun _ _ => by rw [map_add, mul_add, add_mul, add_mul]
      map_smul' := fun _ _ => by rw [map_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]; rfl }
  let M := LinearMap.toMatrix' (Stack.flatten.toLinearMap.comp W)
  have hM (x) : M.mulVec x = Stack.flatten (W x) := LinearMap.toMatrix'_mulVec _ _
  have hcol (i) : M.col i = Stack.flatten (W (Pi.single i 1)) := by rw [←hM, mulVec_single_one]
  let F := Mᴴ*M
  have hentry (i j) : star (F i j) = F i j ∧ ∃ z : ℤ, (z:ℂ) = c*F i j := by
    let A := X (Pi.single i 1)
    let B := X (Pi.single j 1)
    let Z := S⁻¹*A.transpose*S*B
    have ha : Aᴴ = A.transpose := congrArg Matrix.transpose (integral_real (hi i))
    have hg : F i j = (Z*P).trace := by
      change star (M.col i) ⬝ᵥ M.col j = _
      rw [hcol, hcol, flat_trace]
      exact gram_trace H S U P A B hU hS ha hm hp hl hf (hx _) (hy i)
    rw [hg]
    apply restricted_trace H hH P Z hl hf
    · intro v hv
      change (S⁻¹*A.transpose*S*B).mulVec v ∈ H
      rw [←mulVec_mulVec]
      exact hy i _ (hx _ v hv)
    · have hR' : S⁻¹.map (starRingEnd ℂ) = S⁻¹ := by
        symm
        apply Matrix.inv_eq_right_inv
        nth_rw 1 [←hR]
        rw [←Matrix.map_mul, mul_nonsing_inv _ hS]
        simp
      have ht : A.transpose.map (starRingEnd ℂ) = A.transpose := congrArg Matrix.transpose (integral_real (hi i))
      unfold Z
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hR', hR, ht, integral_real (hi j)]
    change FixedSpan.Integral (c • (S⁻¹*A.transpose*S*B))
    rw [←smul_mul_assoc]
    exact integral_mul (hj i) (hi j)
  have hr : F.transpose = F := by
    have hh : Fᴴ = F := by unfold F; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    ext i j
    exact (hentry j i).1.symm.trans (congrFun (congrFun hh i) j)
  refine ⟨c • F, fun i j => (hentry i j).2, ?_, ?_, ?_⟩

  · intro x
    rw [smul_mulVec, smul_eq_zero, or_iff_right hc]
    constructor
    · intro hs v hv
      have hh := Intrinsic.gram_size M x
      change (star x ⬝ᵥ F.mulVec x).re = _ at hh
      rw [hs, dotProduct_zero, Complex.zero_re] at hh
      have hz : M.mulVec x = 0 := funext fun i => norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hh.symm i (Finset.mem_univ i)))
      rw [hM, ←Stack.flatten.map_zero] at hz
      have hw := congrArg (fun A : Matrix J J ℂ => U⁻¹*A*U) (Stack.flatten.injective hz)
      change U⁻¹*(U*X x*P*U⁻¹)*U = _ at hw
      simp only [←mul_assoc, nonsing_inv_mul _ hU, one_mul, mul_zero, zero_mul,
        nonsing_inv_mul_cancel_right _ _ hU] at hw
      rw [←hf v hv, mulVec_mulVec, hw, zero_mulVec]
    intro hs
    have hz : X x * P = 0 := Matrix.ext_iff_mulVec.mpr fun v => by
      rw [←mulVec_mulVec, hs _ (hl v), zero_mulVec]
    have hw : W x = 0 := by change U*X x*P*U⁻¹=0; rw [mul_assoc U, hz, mul_zero, zero_mul]
    change (Mᴴ*M).mulVec x = 0
    rw [←mulVec_mulVec, hM, hw, map_zero, mulVec_zero]
  · have hd : M*D = M := by
      refine Matrix.ext_iff_mulVec.mpr fun x => ?_
      rw [←mulVec_mulVec, hM, hM]
      have ht : X (D.mulVec x)*P = X x*P := Matrix.ext_iff_mulVec.mpr fun v => by
        rw [←mulVec_mulVec, ←mulVec_mulVec, he x _ (hl v)]
      change Stack.flatten (U*X (D.mulVec x)*P*U⁻¹) = Stack.flatten (U*X x*P*U⁻¹)
      rw [mul_assoc U, ht, ←mul_assoc U]
    have hd' : F*D = F := by unfold F; rw [Matrix.mul_assoc, hd]
    have hd'' : F*D⁻¹ = F := by rw [←hd', mul_assoc, mul_nonsing_inv _ hD, mul_one, hd']
    rw [smul_mul_assoc, mul_smul_comm, hd', ←hr, ←transpose_mul, hd'']
  have hpp : P*P=P := Matrix.ext_iff_mulVec.mpr fun v => by rw [←mulVec_mulVec, hf _ (hl v)]
  have hproj := conjugate_bound P U 1 (Uᴴ*U) hU (by simp) hpp hp (by simp)
  have hh (i : J×J) (j : E) : ‖(M*T⁻¹) i j‖ ≤ Fintype.card J * L := by
    change ‖M.mulVec (T⁻¹.col j) i‖ ≤ _
    rw [hM]
    change ‖(U*X (T⁻¹.col j)*P*U⁻¹) i.1 i.2‖ ≤ _
    have hw := entry_mul hL (hb j) hproj i.1 i.2
    rw [mul_one] at hw
    simpa only [←mul_assoc, nonsing_inv_mul_cancel_right _ _ hU] using hw
  intro i j
  rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, norm_smul, mul_assoc ‖c‖]
  exact mul_le_mul_of_nonneg_left (gram_twist M T⁻¹ hr hL hh i j) (norm_nonneg _)

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## Testing a grading certificate on one Hodge space

If the filtered rank is exact, both the infinitesimal tensor action
and its polarization adjoint preserve the Hodge space. The trace
pairing on that space supplies integral equations. Their coefficients
in orthonormal coordinates are bounded independently of the frame.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open Matrix Tensor EndHodge GradingProjector Intrinsic
open scoped Matrix.Norms.Elementwise
open private along from ZilberPink.HodgeHeight.Grading
open private rational_hodge infinitesimal_eq from ZilberPink.HodgeHeight.Grading
open private infinitesimal_change integral_mul from ZilberPink.PointBounds.TensorTests
open private integral_action conjugate_bound from ZilberPink.PointBounds.InvariantTests
open private adjoint_in_lie from ZilberPink.DriftLieProjection

noncomputable section
variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
local notation "W" => Word r m k
local notation "q" => Q.map (algebraMap ℚ ℂ)
local notation "ρ" => rho m k
local notation "δ" => diff m k
local notation "D" => grade w a B

private theorem diff_eq (x : Vec (r*r)) : δ (unpack x) = infinitesimal m k x :=
  (infinitesimal_eq x).symm

private theorem diff_change (x : Vec (r*r)) (T : Mat r) (ht : IsUnit T.det) :
    δ (unpack ((action T).mulVec x)) * ρ T = ρ T * δ (unpack x) := by
  rw [diff_eq, diff_eq]
  exact infinitesimal_change x T ht

private theorem diff_transpose (X : Mat r) : δ X.transpose = (δ X).transpose := by
  ext i j
  have h := along (f := fun t => (expFlow X t).transpose) (X := X.transpose)
    (by simp only [expFlow_zero, transpose_one]) (fun s t => expFlow_deriv X t s)
    (Pi.single j 1 : W → ℂ) i
  have ht := diff_flow X (Pi.single i 1 : W → ℂ) j
  simp only [rho_transpose, mulVec_single_one, col_apply, transpose_apply] at h ht
  exact h.unique ht

private theorem adjoint_bracket (hB : Polarized w a Q B) (X : Mat r)
    (hx : D*X-X*D ∈ lieSpace (rational_pointGroup w a B hB.basis)) :
    let Y := (q)⁻¹ * X.transpose * q
    D*Y-Y*D ∈ lieSpace (rational_pointGroup w a B hB.basis) := by
  intro Y
  obtain ⟨Z, hz, he⟩ := adjoint_in_lie hB hx
  obtain ⟨c, hc⟩ := lie_pointGroup_similitude hB (grade_mem_lie _ _ _ hB.basis)
  have hy : q * Y = X.transpose * q := by
    rw [show Y = _ from rfl, ←mul_assoc, ←mul_assoc, mul_nonsing_inv _ hB.form_unit, one_mul]
  have hd : q * D = c • q - (D).transpose * q := eq_sub_of_add_eq' hc
  have hf : D*Y-Y*D = Z := by
    apply ((isUnit_iff_isUnit_det _).mpr hB.form_unit).mul_left_cancel
    rw [he, mul_sub, ←mul_assoc q D Y, ←mul_assoc q Y D, hy, hd]
    simp only [sub_mul, smul_mul_assoc, mul_assoc, hy, hd, mul_sub, mul_smul_comm,
      transpose_sub, transpose_mul]
    abel
  rwa [hf]

private theorem diff_sharp (hB : Polarized w a Q B) (X : Mat r) :
    δ ((q)⁻¹ * X.transpose * q) = (ρ q)⁻¹ * (δ X).transpose * ρ q := by
  let Y := (q)⁻¹ * X.transpose * q
  have ht := diff_change (m:=m) (k:=k) (pack Y) q hB.form_unit
  rw [action, unpack_mulVec, unpack_pack] at ht
  have hh : q * Y * (q)⁻¹ = X.transpose := by
    rw [show Y = _ from rfl, ←mul_assoc, ←mul_assoc, mul_nonsing_inv _ hB.form_unit, one_mul,
      mul_assoc, mul_nonsing_inv _ hB.form_unit, mul_one]
  rw [hh, diff_transpose] at ht
  have hu := (isUnit_iff_isUnit_det _).mp (rho_isUnit m k ((isUnit_iff_isUnit_det _).mpr hB.form_unit))
  rw [mul_assoc (ρ q)⁻¹, ht, ←mul_assoc (ρ q)⁻¹, nonsing_inv_mul _ hu, one_mul]

local notation "H" => Submodule.span ℂ (hodgeVectors w a B m k p)

private theorem preserves_hodge (hB : Polarized w a Q B) {X : Mat r}
    (hx : D*X-X*D ∈ lieSpace (rational_pointGroup w a B hB.basis))
    {c : ℂ} (hc : c ≠ 0) (hi : FixedSpan.Integral (c • δ X)) :
    ∀ v ∈ H, (δ X).mulVec v ∈ H := by
  have hz : D*(c • X)-(c • X)*D ∈ lieSpace (rational_pointGroup w a B hB.basis) := by
    rw [mul_smul_comm, smul_mul_assoc, ←smul_sub]
    exact (lieSpace _).smul_mem _ hx
  rw [←map_smul] at hi
  change H ≤ (H).comap (δ X).mulVecLin
  apply Submodule.span_le.mpr
  intro v hv
  change (δ X).mulVec v ∈ H
  have h := (H).smul_mem c⁻¹ (Submodule.subset_span (diff_hodge hB hz hi hv))
  simpa only [map_smul, smul_mulVec, inv_smul_smul₀ hc] using h

private theorem clear_adjoint (Q : Matrix (Fin r) (Fin r) ℚ) (hq : Q.det ≠ 0) (m k : ℕ) :
    let S := rho m k (Q.map (algebraMap ℚ ℂ))
    ∃ c : ℂ, c ≠ 0 ∧ ∀ X, FixedSpan.Integral X → FixedSpan.Integral (c • (S⁻¹ * X.transpose * S)) := by
  intro S
  have he : S⁻¹ = rho m k (Q⁻¹.map (algebraMap ℚ ℂ)) := by
    apply inv_eq_right_inv
    rw [show S = _ from rfl, ←rho_mul, ←Matrix.map_mul, mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hq)]
    simp
  obtain ⟨c, hc, hi⟩ := clear_rho m k Q⁻¹
  obtain ⟨b, hb, hj⟩ := clear_rho m k Q
  rw [←he] at hi
  refine ⟨c*b, mul_ne_zero hc hb, fun X hx => ?_⟩
  have ht : FixedSpan.Integral X.transpose := fun i j => hx j i
  simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm] using integral_mul (integral_mul hi ht) hj

private def test (m k : ℕ) (A : Mat (r*r)) : Vec (r*r) →ₗ[ℂ] Matrix (Word r m k) (Word r m k) ℂ :=
  (diff m k).comp ((unpackEquiv r).toLinearMap.comp A.mulVecLin)

local notation "W₀" => torusOperator w a B Complex.I
local notation "D'" => action W₀

private theorem test_stable (hB : Polarized w a Q B) (A : Mat (r*r)) (hi : FixedSpan.Integral A)
    (hA : A * D' = D' * A)
    (hX : ∀ x, D * unpack (A.mulVec x) - unpack (A.mulVec x) * D ∈
      lieSpace (rational_pointGroup w a B hB.basis)) :
    let Y := test m k A
    (∀ i, FixedSpan.Integral (Y (Pi.single i 1))) ∧
    (∀ x v, v ∈ H → (Y x).mulVec v ∈ H) ∧
    (∀ i v, v ∈ H → ((ρ q)⁻¹ * (Y (Pi.single i 1)).transpose * ρ q).mulVec v ∈ H) ∧
    (∀ x v, v ∈ H → (Y ((D').mulVec x)).mulVec v = (Y x).mulVec v) := by
  intro Y
  have h (i) : FixedSpan.Integral (Y (Pi.single i 1)) := by
    change FixedSpan.Integral (δ (unpack (A.mulVec (Pi.single i 1))))
    rw [diff_eq, mulVec_single_one]
    exact integral_action (fun j => hi j i)
  have hx (x v) (hv : v ∈ H) : (Y x).mulVec v ∈ H := by
    have hu (i) : (Y (Pi.single i 1)).mulVec v ∈ H :=
      preserves_hodge hB (hX _) one_ne_zero (by rw [one_smul]; exact h i) v hv
    have he : x = ∑ i, x i • Pi.single i (1:ℂ) := by
      funext j
      simp [Pi.single_apply]
    rw [he, map_sum, sum_mulVec]
    exact (H).sum_mem (fun i _ => by rw [map_smul, smul_mulVec]; exact (H).smul_mem _ (hu i))
  refine ⟨h, hx, ?_, ?_⟩
  · obtain ⟨c, hc, hc'⟩ := clear_adjoint Q hB.nondegenerate m k
    intro i v hv
    let X := unpack (A.mulVec (Pi.single i 1))
    change ((ρ q)⁻¹ * (δ X).transpose * ρ q).mulVec v ∈ H
    rw [←diff_sharp hB]
    exact preserves_hodge hB (adjoint_bracket hB X (hX _)) hc (by rw [diff_sharp hB]; exact hc' _ (h i)) v hv
  have hw : IsUnit (W₀).det := isUnit_iff_ne_zero.mpr (torus_invertible w a B hB.basis
    (torusOperator_mem w a B hB.basis Complex.I_ne_zero))
  have hd (v) (hv : v ∈ H) : (ρ W₀).mulVec v = v := by
    induction hv using Submodule.span_induction with
    | mem _ hv => exact hv.2.1.weil_fixed hB.basis
    | zero => exact mulVec_zero _
    | add _ _ _ _ h g => rw [mulVec_add, h, g]
    | smul _ _ _ h => rw [mulVec_smul, h]
  intro x v hv
  have he : Y ((D').mulVec x) * ρ W₀ = ρ W₀ * Y x := by
    change δ (unpack (A.mulVec ((D').mulVec x))) * ρ W₀ = _
    rw [mulVec_mulVec, hA, ←mulVec_mulVec]
    exact diff_change (A.mulVec x) W₀ hw
  have ht := congrArg (fun X => X.mulVec v) he
  simpa only [←mulVec_mulVec, hd v hv, hd _ (hx x v hv)] using ht

variable (r m k) in
private theorem test_bound :
    ∃ C : ℕ, ∀ (T : Mat r), IsUnit T.det → ∀ (A : Mat (r*r)) (d : ℕ),
      (∀ i j, ‖(action T * A * (action T)⁻¹) i j‖ ≤ d) →
      ∀ i j t, ‖(ρ T * test m k A ((action T)⁻¹.col i) * (ρ T)⁻¹) j t‖ ≤ (C*d:ℕ) := by
  let f := (Stack.flatten.toLinearMap.comp ((diff m k).comp (unpackEquiv r).toLinearMap)).toContinuousLinearMap
  obtain ⟨C, hC⟩ := exists_nat_ge ‖f‖
  refine ⟨C, fun T ht A d hd i j t => ?_⟩
  let x := A.mulVec ((action T)⁻¹.col i)
  let y := (action T).mulVec x
  have hy : y = (action T * A * (action T)⁻¹).col i := by
    unfold y x
    rw [mulVec_mulVec]
    rfl
  have hb : ‖y‖ ≤ d := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    (fun s => by rw [hy]; exact hd _ _)
  have hu := (isUnit_iff_isUnit_det _).mp (rho_isUnit m k ((isUnit_iff_isUnit_det _).mpr ht))
  change ‖(ρ T * δ (unpack x) * (ρ T)⁻¹) j t‖ ≤ _
  rw [←diff_change x T ht, mul_nonsing_inv_cancel_right _ _ hu, Nat.cast_mul]
  exact ((norm_le_pi_norm (f y) (j, t)).trans (f.le_opNorm _)).trans
    (mul_le_mul hC hb (norm_nonneg _) (Nat.cast_nonneg _))

theorem cert_normal {L : Submodule ℂ (Mat r)} (hB : Polarized w a Q B)
    (hL : RationalSpace L) (hc : GradingLie.Closed L) (hg : D ∈ L)
    (P : Projector (form Q) (subspace L)) {T : Mat r} (ht : IsUnit T.det)
    (he : (action T)ᴴ * action T = (D')ᴴ * (form Q).map (algebraMap ℚ ℂ)) :
    P.val * D' = D' * P.val ∧ ∀ i j, ‖(action T * P.val * (action T)⁻¹) i j‖ ≤ 1 := by
  have h := Projector.commute hB hL hc hg P Complex.I Complex.I_ne_zero
  rw [←action_torusOperator w a hB.basis Complex.I_ne_zero] at h
  have hp : P.valᴴ = P.val.transpose := by
    ext i j
    obtain ⟨t, ht'⟩ := rational_of_fixed (fun σ => congrFun (congrFun (P.rational σ) j) i)
    simp [conjTranspose_apply, ←ht']
  exact ⟨h.eq, conjugate_bound _ _ _ _ (isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero))
    he P.square (by rw [hp]; exact P.adj) h.eq⟩

theorem trace_frame (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C : ℕ, ∀ {w a B} (hB : Polarized w a Q B) (L : Submodule ℂ (Mat r)),
      RationalSpace L → GradingLie.Closed L → grade w a B ∈ L →
      Filtered.rank (parabolicSpace a B) L ≤
        Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) →
      ∀ (P : Projector (form Q) (subspace L)) (d : ℤ), FixedSpan.Integral ((d:ℂ) • P.val) →
      ∀ (p : ℤ) (T : Mat r), IsUnit T.det →
      Tᴴ*T = (Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I →
      Tᴴ*T = (torusOperator w a B Complex.I)ᴴ * Q.map (algebraMap ℚ ℂ) →
      (action T)ᴴ * action T = (action (torusOperator w a B Complex.I))ᴴ * (form Q).map (algebraMap ℚ ℂ) →
      ∃ F : Mat (r*r), FixedSpan.Integral F ∧
        (∀ x, F.mulVec x = 0 ↔ ∀ v ∈ Submodule.span ℂ (hodgeVectors w a B m k p),
          (diff m k (unpack (((d:ℂ) • P.val).mulVec x))).mulVec v = 0) ∧
        F * action (torusOperator w a B Complex.I) = (action (torusOperator w a B Complex.I))⁻¹.transpose * F ∧
        ∀ i j, ‖((action T)⁻¹.transpose * F * (action T)⁻¹) i j‖ ≤ (C*d.natAbs^2 : ℕ) := by
  by_cases hq : Q.det = 0
  · exact ⟨0, fun {_ _ _} hB => (hB.nondegenerate hq).elim⟩
  obtain ⟨c, hc, hj⟩ := clear_adjoint Q hq m k
  obtain ⟨K, hK⟩ := exists_nat_ge ‖c‖
  obtain ⟨N, hN⟩ := test_bound r m k
  refine ⟨K * Fintype.card (Word r m k)^6 * N^2, ?_⟩
  intro w a B hB L hL hcl hg hr P d hi p T ht he he' he''
  let A := (d:ℂ) • P.val
  let S := rho m k (Q.map (algebraMap ℚ ℂ))
  let U := rho m k T
  let V := action (torusOperator w a B Complex.I)
  obtain ⟨hpd, hpu⟩ := cert_normal hB hL hcl hg P ht he''
  have hv : IsUnit V.det := isUnit_iff_ne_zero.mpr (action_det_ne (torus_invertible w a B hB.basis
    (torusOperator_mem w a B hB.basis Complex.I_ne_zero)))
  have hS : IsUnit S.det := (isUnit_iff_isUnit_det _).mp (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr hB.form_unit))
  have hU : IsUnit U.det := (isUnit_iff_isUnit_det _).mp (rho_isUnit _ _ ((isUnit_iff_isUnit_det _).mpr ht))
  have hR : S.map (starRingEnd ℂ) = S := by
    unfold S
    rw [←rho_conj]
    congr 1
    ext i j
    simp
  have hA : A * V = V * A := by
    simp only [A, V, Matrix.smul_mul, Matrix.mul_smul, hpd]
  have hX (x) : unpack (A.mulVec x) ∈ L := by
    rw [show A = (d:ℂ) • P.val from rfl, smul_mulVec]
    exact L.smul_mem _ (P.lands x)
  obtain ⟨hI, hx, hy, hz⟩ := test_stable (m:=m) (k:=k) (p:=p) hB A hi hA
    (fun x => bracket_of_rank hB hL hcl hg hr _ (hX x))
  have hb (i j) : ‖(action T * A * (action T)⁻¹) i j‖ ≤ d.natAbs := by
    rw [show A = (d:ℂ) • P.val from rfl, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, norm_smul,
      Complex.norm_intCast, ←Int.cast_abs, ←Nat.cast_natAbs]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hpu i j)
  obtain ⟨F, hF, hf, hfv, hb'⟩ := trace_test (test m k A) (Submodule.span ℂ (hodgeVectors w a B m k p))
    S U V (action T) c (N*d.natAbs:ℕ) hc (by positivity) hv hU hS hR rational_hodge
    (fun v hv' => (tensor_metric hB he he' v hv').1.symm) hI (fun i => hj _ (hI i)) hx hy hz
    (hN T ht A d.natAbs hb)
  refine ⟨F, hF, hf, hfv, fun i j => (hb' i j).trans ?_⟩
  push_cast
  rw [mul_pow, ←mul_assoc]
  gcongr

end
end ZilberPink.Coordinates.QuadraticLie
