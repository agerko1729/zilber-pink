import ZilberPink.HodgeProductCharacter
import ZilberPink.FilteredDetector
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Hodge tensors, the filtration and Mathlib tensor products

## Mixed tensors in a single fiber

The coefficient matrix of a tensor with p factors of V and q
factors of its dual has p row and q column indices. Invariance
under T is an intertwining identity with no denominators involving T.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Matrix Set Plucker
noncomputable section
variable {r : ℕ}

abbrev Index (r p : ℕ) := Fin p → Fin r

/-- No Tate object is added. An empty power is the tensor unit. -/
structure Mixed (r : ℕ) where
  p : ℕ
  q : ℕ
  coeff : Matrix (Index r p) (Index r q) ℚ

namespace Mixed

def matrix (x : Mixed r) : Matrix (Index r x.p) (Index r x.q) ℂ :=
  x.coeff.map (algebraMap ℚ ℂ)

def FixedBy (x : Mixed r) (T : Mat r) : Prop :=
  power x.p T * x.matrix = x.matrix * power x.q T

theorem fixed_mul (x : Mixed r) {S T : Mat r} (hs : x.FixedBy S) (ht : x.FixedBy T) :
    x.FixedBy (S * T) := by
  unfold FixedBy at *
  rw [power_mul, power_mul, Matrix.mul_assoc, ht, ← Matrix.mul_assoc, hs, Matrix.mul_assoc]

theorem fixed_inv (x : Mixed r) {T : Mat r} (hT : T.det ≠ 0) (ht : x.FixedBy T) :
    x.FixedBy T⁻¹ := by
  unfold FixedBy at *
  have h := congrArg (fun A => power x.p T⁻¹ * A * power x.q T⁻¹) ht
  have hu := isUnit_iff_ne_zero.mpr hT
  dsimp only at h
  rw [← Matrix.mul_assoc (power x.p T⁻¹) (power x.p T), ← power_mul, T.nonsing_inv_mul hu,
    power_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← power_mul,
    T.mul_nonsing_inv hu, power_one, Matrix.mul_one] at h
  exact h.symm

open MvPolynomial in
private def equation (x : Mixed r) (i : Index r x.p) (j : Index r x.q) :
    MvPolynomial (Fin r × Fin r) ℚ :=
  (∑ k, (∏ a, X (i a, k a)) * C (x.coeff k j)) -
  (∑ k, C (x.coeff i k) * (∏ a, X (k a, j a)))

open MvPolynomial in
private theorem fixed_iff (x : Mixed r) (T : Mat r) :
    x.FixedBy T ↔ ∀ i j, eval₂ (algebraMap ℚ ℂ) (fun ij => T ij.1 ij.2) (x.equation i j) = 0 := by
  simp only [equation, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_prod, eval₂_X, eval₂_C, sub_eq_zero]
  exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => Matrix.ext h⟩

/-- Simultaneous pointwise stabilizer inside GL. -/
def stabilizer (c : Set (Mixed r)) : Set (Mat r) :=
  {T | T.det ≠ 0 ∧ ∀ x ∈ c, x.FixedBy T}

theorem rational_stabilizer (c : Set (Mixed r)) : RationalGroup (stabilizer c) where
  equations := by
    refine ⟨{f | ∃ x ∈ c, ∃ i j, f = x.equation i j}, ?_⟩
    ext T
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro h _ ⟨x,hx,i,j,rfl⟩
      exact (fixed_iff x T).mp (h x hx) i j
    · intro h x hx
      exact (fixed_iff x T).mpr fun i j => h _ ⟨x,hx,i,j,rfl⟩
  one_mem := ⟨by simp, fun _ _ => by simp [FixedBy]⟩
  mul_mem T hT S hS := ⟨by rw [det_mul]; exact mul_ne_zero hT.1 hS.1,
    fun x hx => x.fixed_mul (hT.2 x hx) (hS.2 x hx)⟩
  inverse_mem T hT := by
    have hu := isUnit_iff_ne_zero.mpr hT.1
    exact ⟨T⁻¹, ⟨by simpa using hT.1, fun x hx => x.fixed_inv hT.1 (hT.2 x hx)⟩,
      T.mul_nonsing_inv hu, T.nonsing_inv_mul hu⟩

end Mixed
end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Type (0,0) in mixed tensors

In a splitting frame the row indices contribute their Hodge bidegrees
and the dual column indices contribute the negatives. Equality of
the first indices and total weights is equivalent to torus invariance.
-/

namespace ZilberPink.Coordinates.HodgeClasses.Mixed
open Matrix Plucker HodgeProduct
open private Tensor.power_diagonal from ZilberPink.DetectorWeight
open private Tensor.zpow_sum from ZilberPink.TensorCut
noncomputable section
variable {r : ℕ}

/-- Only entries of bidegree (0,0) may be nonzero in the Hodge frame. -/
def IsHodge (x : Mixed r) (w : ℤ) (a : Fin r → ℤ) (F : Mat r) : Prop :=
  ∀ i j, (power x.p F⁻¹ * x.matrix * power x.q F) i j ≠ 0 →
    (∑ l, a (i l)) = (∑ l, a (j l)) ∧ w * x.p = w * x.q

private theorem chi_eq {u v p q : ℤ} (h : ∀ z : ℂ, z ≠ 0 → chi u p z = chi v q z) :
    p = q ∧ u = v := by
  have he (m n : ℤ) : chi m n 2 = (2 : ℂ)^m := by
    rw [chi, show star (2 : ℂ) = 2 by norm_num, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),
      show n + (m - n) = m by omega]
  have hw : u = v := by
    have ht := h 2 (by norm_num)
    rw [he, he] at ht
    apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
    simpa only [norm_zpow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] using congrArg norm ht
  subst v
  exact ⟨chi_injective h, rfl⟩

private theorem diagonal_power (n : ℕ) (w : ℤ) (a : Fin r → ℤ) {z : ℂ} (hz : z ≠ 0) :
    power n (diagonal (fun l => chi w (a l) z)) =
      diagonal (fun i : Index r n => chi (w * n) (∑ l, a (i l)) z) := by
  rw [Tensor.power_diagonal]
  congr 1
  funext i
  simp only [chi, Finset.prod_mul_distrib, ← Tensor.zpow_sum hz, ← Tensor.zpow_sum (star_ne_zero.mpr hz),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℤ)]

private theorem fixed_conjugate (x : Mixed r) {F : Mat r} (hF : F.det ≠ 0) (A : Mat r) :
    x.FixedBy (F * A * F⁻¹) ↔
      power x.p A * (power x.p F⁻¹ * x.matrix * power x.q F) =
        (power x.p F⁻¹ * x.matrix * power x.q F) * power x.q A := by
  have hu := isUnit_iff_ne_zero.mpr hF
  have h₁ (n : ℕ) : power n F * power n F⁻¹ = 1 := by rw [← power_mul, F.mul_nonsing_inv hu, power_one]
  have h₂ (n : ℕ) : power n F⁻¹ * power n F = 1 := by rw [← power_mul, F.nonsing_inv_mul hu, power_one]
  have hc (n : ℕ) (B : Matrix (Index r n) (Index r x.q) ℂ) :
      power n F * (power n F⁻¹ * B) = B := by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have hd (n : ℕ) (B : Matrix (Index r n) (Index r x.q) ℂ) :
      power n F⁻¹ * (power n F * B) = B := by rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  unfold FixedBy
  constructor
  · intro h
    have ht := congrArg (fun B => power x.p F⁻¹ * B * power x.q F) h
    simpa only [power_mul, Matrix.mul_assoc, hd, h₂, Matrix.mul_one] using ht
  · intro h
    have ht := congrArg (fun B => power x.p F * B * power x.q F⁻¹) h
    simpa only [power_mul, Matrix.mul_assoc, hc, h₁, Matrix.mul_one] using ht

private theorem fixed_torus (x : Mixed r) {w : ℤ} {a : Fin r → ℤ} {F : Mat r} (hF : F.det ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    x.FixedBy (torusOperator w a F z) ↔
      ∀ i j, (power x.p F⁻¹ * x.matrix * power x.q F) i j ≠ 0 →
        chi (w * x.p) (∑ l, a (i l)) z = chi (w * x.q) (∑ l, a (j l)) z := by
  change x.FixedBy (F * diagonal (fun l => chi w (a l) z) * F⁻¹) ↔ _
  rw [fixed_conjugate x hF, diagonal_power _ _ _ hz, diagonal_power _ _ _ hz]
  constructor
  · intro h i j hij
    have he := congrFun (congrFun h i) j
    rw [diagonal_mul, mul_diagonal] at he
    exact mul_right_cancel₀ hij (he.trans (mul_comm _ _))
  · intro h
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hij : (power x.p F⁻¹ * x.matrix * power x.q F) i j = 0
    · rw [hij, mul_zero, zero_mul]
    · rw [h i j hij, mul_comm]

/-- A rational mixed tensor has type (0,0) precisely when the full Hodge
torus fixes it. This includes the empty powers and the zero tensor. -/
theorem isHodge_iff (x : Mixed r) {w : ℤ} {a : Fin r → ℤ} {F : Mat r} (hF : F.det ≠ 0) :
    x.IsHodge w a F ↔ ∀ T ∈ hodgeTorus w a F, x.FixedBy T := by
  constructor
  · rintro h T ⟨z, hz, hT⟩
    rw [(torusOperator_iff w a F hF z T).mpr hT, fixed_torus x hF hz]
    intro i j hij
    obtain ⟨ha, hw⟩ := h i j hij
    rw [ha, hw]
  · intro h i j hij
    exact chi_eq fun z hz =>
      (fixed_torus x hF hz).mp (h _ (torusOperator_mem w a F hF hz)) i j hij

end
end ZilberPink.Coordinates.HodgeClasses.Mixed

/-!
## Rational Hodge classes and the tensor filtration

In total weight zero a rational mixed tensor lies in the zeroth step
of the Hodge filtration precisely when it has type (0,0).
Conjugation supplies the opposite inequality in a splitting frame.
The filtration test itself is independent of the choice of frame.
-/

namespace ZilberPink.Coordinates.HodgeClasses.Mixed
open Matrix Plucker
open private Tensor.conj_column_index from ZilberPink.FilteredDetector
noncomputable section
variable {r : ℕ} (x : Mixed r) {w : ℤ} {a : Fin r → ℤ}
  {Q : Matrix (Fin r) (Fin r) ℚ} {F S : Mat r}

/-- Coefficients in the given frame and its dual. -/
def inFrame (F : Mat r) : Matrix (Index r x.p) (Index r x.q) ℂ :=
  power x.p F⁻¹ * x.matrix * power x.q F

/-- Membership in the zeroth step of the mixed tensor filtration. -/
def InFiltration0 (a : Fin r → ℤ) (F : Mat r) : Prop :=
  ∀ i j, x.inFrame F i j ≠ 0 → (∑ l, a (j l)) ≤ (∑ l, a (i l))

private theorem recover_frame (hF : F.det ≠ 0) :
    power x.p F * x.inFrame F * power x.q F⁻¹ = x.matrix := by
  have he (n : ℕ) : power n F * power n F⁻¹ = 1 := by
    rw [← power_mul, F.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hF), power_one]
  simp only [inFrame, ← Matrix.mul_assoc, he, Matrix.one_mul]
  rw [Matrix.mul_assoc, he, Matrix.mul_one]

theorem inFrame_eq_zero_iff (hF : F.det ≠ 0) : x.inFrame F = 0 ↔ x.coeff = 0 := by
  constructor
  · intro h
    have hm := x.recover_frame hF
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at hm
    ext i j
    have he := congrFun (congrFun hm.symm i) j
    change (x.coeff i j : ℂ) = 0 at he
    exact Rat.cast_eq_zero.mp he
  · intro h
    simp [inFrame, matrix, h]

/-- A nonzero entry after changing frames comes from some nonzero
entry before the change, with nonzero transition coefficients. -/
private theorem source_entry {p q : ℕ} {A B : Mat r} {Y : Matrix (Index r p) (Index r q) ℂ}
    {i : Index r p} {j : Index r q} (h : (power p A * Y * power q B) i j ≠ 0) :
    ∃ k l, power p A i k ≠ 0 ∧ Y k l ≠ 0 ∧ power q B l j ≠ 0 := by
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h', hb⟩ := mul_ne_zero_iff.mp hl
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  obtain ⟨ha, hy⟩ := mul_ne_zero_iff.mp hk
  exact ⟨k, l, ha, hy, hb⟩

private theorem change_frame (hF : F.det ≠ 0) (S : Mat r) :
    x.inFrame S = power x.p (S⁻¹ * F) * x.inFrame F * power x.q (F⁻¹ * S) := by
  change power x.p S⁻¹ * x.matrix * power x.q S = _
  rw [← x.recover_frame hF]
  simp only [power_mul, Matrix.mul_assoc]

private theorem power_step {n : ℕ} (hS : S.det ≠ 0) (hs : ∀ p, step a F p ⊆ step a S p)
    {i j : Index r n} (h : power n (S⁻¹ * F) i j ≠ 0) : (∑ l, a (j l)) ≤ (∑ l, a (i l)) := by
  apply Finset.sum_le_sum
  intro l hl
  by_contra hn
  apply Finset.prod_ne_zero_iff.mp h l hl
  exact (mem_step_iff a S (isUnit_iff_ne_zero.mpr hS) _ _).mp
    (hs _ (column_mem_step a F (j l))) (i l) hn

/-- The test also works in a filtration frame that does not split the
Hodge decomposition. -/
theorem inFiltration0_iff_of_step_eq (hF : F.det ≠ 0) (hS : S.det ≠ 0)
    (hs : ∀ p, step a F p = step a S p) : x.InFiltration0 a F ↔ x.InFiltration0 a S := by
  have aux {A B : Mat r} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
      (he : ∀ p, step a A p = step a B p) (h : x.InFiltration0 a A) : x.InFiltration0 a B := by
    intro i j hij
    rw [x.change_frame hA] at hij
    obtain ⟨k, l, hk, hkl, hl⟩ := source_entry hij
    exact (power_step hA (fun p => (he p).ge) hl).trans
      ((h k l hkl).trans (power_step hB (fun p => (he p).le) hk))
  exact ⟨aux hF hS hs, aux hS hF (fun p => (hs p).symm)⟩

/-! ## Conjugation in a splitting frame -/

local notation "σ" => starRingEnd ℂ

private theorem power_conj (n : ℕ) (A : Mat r) : (power n A).map σ = power n (A.map σ) := by
  ext i j
  exact map_prod σ (fun l => A (i l) (j l)) Finset.univ

private theorem frame_conj (hF : F.det ≠ 0) :
    let U := F⁻¹ * F.map σ
    x.inFrame F = power x.p U * (x.inFrame F).map σ * power x.q (U.map σ) := by
  have hr : x.matrix.map σ = x.matrix := by
    ext i j
    exact map_ratCast σ (x.coeff i j)
  have hc : (F.map σ).map σ = F := by
    ext i j
    exact star_star _
  have he := congrArg (fun A => A.map σ) (x.recover_frame hF)
  simp only [Matrix.map_mul, power_conj, hr] at he
  change power x.p F⁻¹ * x.matrix * power x.q F = _
  rw [← he]
  simp only [Matrix.map_mul, hc, power_mul, Matrix.mul_assoc]

private theorem power_opposite {n : ℕ} (hF : Polarized w a Q F) {i j : Index r n}
    (h : power n (F⁻¹ * F.map σ) i j ≠ 0) : (∑ l, a (i l)) = w * n - (∑ l, a (j l)) := by
  have he (l : Fin n) : a (i l) = w - a (j l) :=
    Tensor.conj_column_index hF (Finset.prod_ne_zero_iff.mp h l (Finset.mem_univ l))
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (n : ℤ)]

/-- In total weight zero, rationality makes the filtration inequality
in a splitting frame an equality on each nonzero coefficient. -/
theorem isHodge_iff_filtration_of_weight_eq (hF : Polarized w a Q F) (hw : w * x.p = w * x.q) :
    x.IsHodge w a F ↔ x.InFiltration0 a F := by
  refine ⟨fun h i j hij => (h i j hij).1.ge, ?_⟩
  intro h i j hij
  have hle := h i j hij
  have ht : x.inFrame F i j ≠ 0 := hij
  rw [x.frame_conj hF.basis] at ht
  obtain ⟨k, l, hk, hkl, hl⟩ := source_entry ht
  have hp := power_opposite hF hk
  rw [← power_conj] at hl
  have hq := power_opposite hF (star_ne_zero.mp hl)
  have hs := h k l (star_ne_zero.mp hkl)
  exact ⟨by omega, hw⟩

/-- A nonzero rational tensor has type (0,0) precisely when it has
total weight zero and lies in the zeroth filtration step. The zero
tensor is of type (0,0) also in formats of nonzero total weight. -/
theorem isHodge_iff_filtration (hF : Polarized w a Q F) :
    x.IsHodge w a F ↔ x.coeff = 0 ∨ (w * x.p = w * x.q ∧ x.InFiltration0 a F) := by
  by_cases hw : w * x.p = w * x.q
  · rw [x.isHodge_iff_filtration_of_weight_eq hF hw]
    refine ⟨fun h => Or.inr ⟨hw, h⟩, ?_⟩
    rintro (hz | ⟨_, h⟩)
    · simp [InFiltration0, (x.inFrame_eq_zero_iff hF.basis).mpr hz]
    · exact h
  simp only [hw, false_and, or_false, ← x.inFrame_eq_zero_iff hF.basis]
  constructor
  · intro h
    ext i j
    by_contra hn
    exact hw (h i j hn).2
  intro hz i j hij
  exact (hij (congrFun (congrFun hz i) j)).elim

end
end ZilberPink.Coordinates.HodgeClasses.Mixed

/-!
## Mixed tensor coordinates

In a basis and its dual, row tuples index the vector factors and
column tuples index the covector factors. Either tuple can be empty.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Module Matrix
noncomputable section

abbrev MixedTensor (K E : Type*) [Field K] [AddCommGroup E] [Module K E] (p q : ℕ) :=
  TensorProduct K (PiTensorProduct K (fun _ : Fin p => E))
    (PiTensorProduct K (fun _ : Fin q => Dual K E))

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {r : ℕ}

def tensorBasis (b : Basis (Fin r) K E) (p q : ℕ) :
    Basis (Index r p × Index r q) K (MixedTensor K E p q) :=
  (Basis.piTensorProduct (fun _ : Fin p => b)).tensorProduct
    (Basis.piTensorProduct (fun _ : Fin q => b.dualBasis))

def tensorCoordinates (b : Basis (Fin r) K E) (p q : ℕ) :
    MixedTensor K E p q ≃ₗ[K] Matrix (Index r p) (Index r q) K :=
  (tensorBasis b p q).equivFun ≪≫ₗ LinearEquiv.curry K K _ _ ≪≫ₗ Matrix.ofLinearEquiv K

/-- The action on covectors is precomposition with the inverse. -/
def tensorAction (p q : ℕ) (g : E ≃ₗ[K] E) : MixedTensor K E p q ≃ₗ[K] MixedTensor K E p q :=
  TensorProduct.congr (PiTensorProduct.congr (fun _ : Fin p => g))
    (PiTensorProduct.congr (fun _ : Fin q => g.symm.dualMap))

/-- Over the complex numbers this agrees definitionally with `Plucker.power`. -/
def matrixPower (p : ℕ) (T : Matrix (Fin r) (Fin r) K) : Matrix (Index r p) (Index r p) K :=
  fun i j => ∏ a, T (i a) (j a)

variable (b : Basis (Fin r) K E) {p q : ℕ}

theorem tensorCoordinates_pure (x : Fin p → E) (y : Fin q → Dual K E) (i : Index r p) (j : Index r q) :
    tensorCoordinates b p q (TensorProduct.tmul K (PiTensorProduct.tprod K x) (PiTensorProduct.tprod K y)) i j =
      (∏ a, b.repr (x a) (i a)) * (∏ a, y a (b (j a))) := by
  change (tensorBasis b p q).repr _ (i, j) = _
  simp only [tensorBasis, Basis.tensorProduct_repr_tmul_apply, Basis.piTensorProduct_repr_tprod_apply,
    Basis.dualBasis_repr, smul_eq_mul, mul_comm]

private theorem matrix_mul_symm (g : E ≃ₗ[K] E) :
    LinearMap.toMatrix b b g.toLinearMap * LinearMap.toMatrix b b g.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix_comp b b b, LinearEquiv.comp_symm, LinearMap.toMatrix_id]

private theorem action_entry (g : E ≃ₗ[K] E) (i u : Index r p) (j v : Index r q) :
    LinearMap.toMatrix (tensorBasis b p q) (tensorBasis b p q) (tensorAction p q g).toLinearMap (i, j) (u, v) =
      matrixPower p (LinearMap.toMatrix b b g.toLinearMap) i u *
        matrixPower q (LinearMap.toMatrix b b g.toLinearMap)⁻¹ v j := by
  rw [LinearMap.toMatrix_apply, Matrix.inv_eq_right_inv (matrix_mul_symm b g)]
  change tensorCoordinates b p q (tensorAction p q g (tensorBasis b p q (u, v))) i j = _
  rw [tensorBasis, Basis.tensorProduct_apply, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply,
    tensorAction, TensorProduct.congr_tmul, PiTensorProduct.congr_tprod, PiTensorProduct.congr_tprod,
    tensorCoordinates_pure]
  simp only [matrixPower, LinearMap.toMatrix_apply, LinearEquiv.dualMap_apply, Basis.dualBasis_apply,
    LinearEquiv.coe_coe]

/-- In these coordinates the vector factors multiply on the left and
the inverse matrix on the covector factors multiplies on the right. -/
theorem tensorCoordinates_action (g : E ≃ₗ[K] E) (x : MixedTensor K E p q) :
    let T := LinearMap.toMatrix b b g.toLinearMap
    tensorCoordinates b p q (tensorAction p q g x) =
      matrixPower p T * tensorCoordinates b p q x * matrixPower q T⁻¹ := by
  intro T
  let B := tensorBasis b p q
  have h := LinearMap.toMatrix_mulVec_repr B B (tensorAction p q g).toLinearMap x
  ext i j
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine (congrFun h (i, j)).symm.trans ?_
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, B, action_entry]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact (mul_right_comm _ _ _).trans (mul_assoc _ _ _)

/-- The polynomial intertwining test is pointwise invariance of
the corresponding tensor under the usual action of an automorphism. -/
theorem Mixed.fixedBy_iff_tensor {V : Type*} [AddCommGroup V] [Module ℂ V] (x : Mixed r)
    (c : Basis (Fin r) ℂ V) (g : V ≃ₗ[ℂ] V) :
    let v := (tensorCoordinates c x.p x.q).symm x.matrix
    x.FixedBy (LinearMap.toMatrix c c g.toLinearMap) ↔ tensorAction x.p x.q g v = v := by
  intro v
  let T := LinearMap.toMatrix c c g.toLinearMap
  have hu : IsUnit T.det := Matrix.isUnit_det_of_right_inverse (matrix_mul_symm c g)
  rw [← (tensorCoordinates c x.p x.q).injective.eq_iff, tensorCoordinates_action,
    show tensorCoordinates c x.p x.q v = x.matrix from LinearEquiv.apply_symm_apply _ _]
  change Plucker.power x.p T * x.matrix = x.matrix * Plucker.power x.q T ↔
    Plucker.power x.p T * x.matrix * Plucker.power x.q T⁻¹ = x.matrix
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, ← Plucker.power_mul, T.mul_nonsing_inv hu, Plucker.power_one, Matrix.mul_one]
  intro h
  have hh := congrArg (· * Plucker.power x.q T) h
  dsimp only at hh
  rwa [Matrix.mul_assoc, ← Plucker.power_mul, T.nonsing_inv_mul hu, Plucker.power_one, Matrix.mul_one] at hh

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## The filtration on mixed tensor products

In a decreasing filtration the dual step at j annihilates the step
at 1 − j. In an adapted basis the filtration on a mixed tensor
therefore uses the sum of row labels minus the sum of column labels.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Module
noncomputable section

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {r p q : ℕ}

/-- Pure products of total filtration index at least k span this step. -/
def tensorFiltration (F : ℤ → Submodule K E) (p q : ℕ) (k : ℤ) : Submodule K (MixedTensor K E p q) :=
  Submodule.span K {v | ∃ (i : Fin p → ℤ) (j : Fin q → ℤ) (x : Fin p → E) (y : Fin q → Dual K E),
    (∀ l, x l ∈ F (i l)) ∧ (∀ l, y l ∈ (F (1 - j l)).dualAnnihilator) ∧
    k ≤ (∑ l, i l) + (∑ l, j l) ∧
    TensorProduct.tmul K (PiTensorProduct.tprod K x) (PiTensorProduct.tprod K y) = v}

theorem tensorFiltration_antitone (F : ℤ → Submodule K E) (p q : ℕ) :
    Antitone (tensorFiltration F p q) := by
  intro k l h
  apply Submodule.span_mono
  rintro v ⟨i, j, x, y, hx, hy, hl, he⟩
  exact ⟨i, j, x, y, hx, hy, h.trans hl, he⟩

def AdaptedBasis (b : Basis (Fin r) K E) (a : Fin r → ℤ) (F : ℤ → Submodule K E) : Prop :=
  ∀ k, F k = Submodule.span K (b '' {i | k ≤ a i})

private theorem mem_span_iff {I : Type*} (b : Basis I K E) (S : Set I) (x : E) :
    x ∈ Submodule.span K (b '' S) ↔ ∀ i, b.repr x i ≠ 0 → i ∈ S := by
  rw [b.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff]

variable {b : Basis (Fin r) K E} {a : Fin r → ℤ} {F : ℤ → Submodule K E}

theorem adaptedBasis_iff : AdaptedBasis b a F ↔ ∀ k x, x ∈ F k ↔ ∀ i, b.repr x i ≠ 0 → k ≤ a i := by
  constructor
  · intro h k x
    rw [h k, mem_span_iff]
    rfl
  intro h k
  ext x
  rw [h, mem_span_iff]
  rfl

/-- Both exponents may be zero. The criterion uses only the filtration
and an adapted basis, without a choice of Hodge decomposition. -/
theorem mem_tensorFiltration_iff (hb : AdaptedBasis b a F) (k : ℤ) (v : MixedTensor K E p q) :
    v ∈ tensorFiltration F p q k ↔ ∀ i j, tensorCoordinates b p q v i j ≠ 0 →
      k ≤ (∑ l, a (i l)) - ∑ l, a (j l) := by
  let B := tensorBasis b p q
  let S := {s : Index r p × Index r q | k ≤ (∑ l, a (s.1 l)) - ∑ l, a (s.2 l)}
  have hs (t : ℤ) (i : Fin r) (hi : t ≤ a i) : b i ∈ F t := by
    rw [hb t]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hf := adaptedBasis_iff.mp hb
  have he : tensorFiltration F p q k = Submodule.span K (B '' S) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨I, J, x, y, hx, hy, hk, rfl⟩
      apply (mem_span_iff B S _).mpr
      rintro ⟨i, j⟩ hn
      change tensorCoordinates b p q _ i j ≠ 0 at hn
      rw [tensorCoordinates_pure, mul_ne_zero_iff] at hn
      have hi : (∑ l, I l) ≤ ∑ l, a (i l) :=
        Finset.sum_le_sum fun l hl => (hf _ _).mp (hx l) _ (Finset.prod_ne_zero_iff.mp hn.1 l hl)
      have hj : (∑ l, J l) ≤ ∑ l, -a (j l) := by
        refine Finset.sum_le_sum fun l hl => ?_
        by_contra! h
        apply Finset.prod_ne_zero_iff.mp hn.2 l hl
        exact (Submodule.mem_dualAnnihilator _).mp (hy l) _ (hs (1 - J l) (j l) (by omega))
      rw [Finset.sum_neg_distrib] at hj
      exact hk.trans (by simpa only [sub_eq_add_neg] using add_le_add hi hj)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    refine Submodule.subset_span ⟨fun l => a (i l), fun l => -a (j l),
      fun l => b (i l), fun l => b.dualBasis (j l), fun l => hs _ _ le_rfl, ?_, ?_, ?_⟩
    · intro l
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro u hu
      rw [Basis.dualBasis_apply]
      by_contra hn
      have h : 1 - (-a (j l)) ≤ a (j l) := (hf _ _).mp hu _ hn
      omega
    · change k ≤ (∑ l, a (i l)) - ∑ l, a (j l) at hij
      simpa only [Finset.sum_neg_distrib, sub_eq_add_neg] using hij
    · simp only [B, tensorBasis, Basis.tensorProduct_apply, Basis.piTensorProduct_apply]
  rw [he, mem_span_iff]
  exact ⟨fun h i j => h (i, j), fun h s => h s.1 s.2⟩

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Mixed tensors in a filtration frame

The columns of a frame specify a new basis in the given marking.
On mixed tensor coefficients the change to the new basis acts
by the inverse frame on the left and the frame on the right.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Module Matrix
noncomputable section
variable {r p q : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {F : Mat r}

/-- In the marking given by `b`, the new basis vectors are the columns of `F`. -/
def frameBasis (b : Basis (Fin r) ℂ E) (hF : F.det ≠ 0) : Basis (Fin r) ℂ E :=
  b.map (F.toLinearEquiv b (isUnit_iff_ne_zero.mpr hF))

private theorem coordinates_map (b : Basis (Fin r) ℂ E) (g : E ≃ₗ[ℂ] E) (v : MixedTensor ℂ E p q) :
    tensorCoordinates (b.map g) p q v = tensorCoordinates b p q (tensorAction p q g.symm v) := by
  have he : (tensorCoordinates (b.map g) p q).toLinearMap =
      (tensorCoordinates b p q).toLinearMap.comp (tensorAction p q g.symm).toLinearMap := by
    apply (tensorBasis b p q).ext
    rintro ⟨s, t⟩
    change tensorCoordinates (b.map g) p q (tensorBasis b p q (s, t)) =
      tensorCoordinates b p q (tensorAction p q g.symm (tensorBasis b p q (s, t)))
    ext i j
    simp only [tensorBasis, Basis.tensorProduct_apply, Basis.piTensorProduct_apply,
      tensorAction, TensorProduct.congr_tmul, PiTensorProduct.congr_tprod, tensorCoordinates_pure,
      Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_symm]
  exact LinearMap.congr_fun he v

/-- Coordinates of the same mixed tensor after a change of basis. -/
theorem tensorCoordinates_frameBasis (b : Basis (Fin r) ℂ E) (hF : F.det ≠ 0)
    (v : MixedTensor ℂ E p q) :
    tensorCoordinates (frameBasis b hF) p q v =
      Plucker.power p F⁻¹ * tensorCoordinates b p q v * Plucker.power q F := by
  let g := F.toLinearEquiv b (isUnit_iff_ne_zero.mpr hF)
  have he : LinearMap.toMatrix b b g.symm.toLinearMap = F⁻¹ := by
    change LinearMap.toMatrix b b (Matrix.toLin b b F⁻¹) = _
    rw [LinearMap.toMatrix_toLin]
  change tensorCoordinates (b.map g) p q v = _
  rw [coordinates_map, tensorCoordinates_action, he, F.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hF)]
  rfl

theorem Mixed.tensorCoordinates_frame (x : Mixed r) (b : Basis (Fin r) ℂ E) (hF : F.det ≠ 0) :
    tensorCoordinates (frameBasis b hF) x.p x.q ((tensorCoordinates b x.p x.q).symm x.matrix) =
      x.inFrame F := by
  rw [tensorCoordinates_frameBasis, LinearEquiv.apply_symm_apply]
  rfl

local notation "b₀" => Pi.basisFun ℂ (Fin r)

theorem frameBasis_column (hF : F.det ≠ 0) (j : Fin r) :
    frameBasis b₀ hF j = fun i => F i j := by
  change Matrix.toLin b₀ b₀ F (b₀ j) = _
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
  rfl

private theorem frameBasis_repr (hF : F.det ≠ 0) (v : Vec r) (i : Fin r) :
    (frameBasis b₀ hF).repr v i = F⁻¹.mulVec v i := by
  change (b₀).repr (Matrix.toLin b₀ b₀ F⁻¹ v) i = _
  rw [Pi.basisFun_repr, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]

/-- The coordinate filtration step is the span of the indicated
adapted basis vectors. -/
theorem stepSpace_eq_span (a : Fin r → ℤ) (hF : F.det ≠ 0) (k : ℤ) :
    stepSpace a F k = Submodule.span ℂ (frameBasis b₀ hF '' {j | k ≤ a j}) := by
  ext v
  change v ∈ step a F k ↔ _
  rw [mem_step_iff a F (isUnit_iff_ne_zero.mpr hF), Basis.mem_span_image]
  simp only [Set.subset_def, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, frameBasis_repr]
  exact ⟨fun h i hi => by_contra fun hn => hi (h i hn), fun h i hi => by_contra fun hn => hi (h i hn)⟩

theorem frameBasis_adapted (a : Fin r → ℤ) (hF : F.det ≠ 0) :
    AdaptedBasis (frameBasis b₀ hF) a (stepSpace a F) :=
  stepSpace_eq_span a hF

/-- The coordinate test gives the zeroth step of the filtration
induced from the vector space and its dual. -/
theorem Mixed.inFiltration0_iff_tensorFiltration (x : Mixed r) (a : Fin r → ℤ) (hF : F.det ≠ 0) :
    x.InFiltration0 a F ↔
      (tensorCoordinates b₀ x.p x.q).symm x.matrix ∈ tensorFiltration (stepSpace a F) x.p x.q 0 := by
  rw [mem_tensorFiltration_iff (frameBasis_adapted a hF), x.tensorCoordinates_frame]
  simp only [Mixed.InFiltration0, sub_nonneg]

/-- On the coordinate fiber the type (0,0) test is equivalent to
weight zero and membership in the tensor product filtration.
The zero tensor is allowed in every weight. -/
theorem Mixed.isHodge_iff_tensorFiltration (x : Mixed r) {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} (hF : Polarized w a Q F) :
    let v := (tensorCoordinates b₀ x.p x.q).symm x.matrix
    x.IsHodge w a F ↔ v = 0 ∨ (w * x.p = w * x.q ∧ v ∈ tensorFiltration (stepSpace a F) x.p x.q 0) := by
  intro v
  have he : v = 0 ↔ x.coeff = 0 := by
    rw [← x.inFrame_eq_zero_iff hF.basis, ← x.tensorCoordinates_frame b₀ hF.basis]
    exact ((tensorCoordinates (frameBasis b₀ hF.basis) x.p x.q).map_eq_zero_iff).symm
  rw [x.isHodge_iff_filtration hF, he, x.inFiltration0_iff_tensorFiltration a hF.basis]

end
end ZilberPink.Coordinates.HodgeClasses
