import ZilberPink.HodgeHeight.Commutant

/-! # The trace determinant on the integral commutant -/

/-!
## The trace discriminant of the integral commutant

Polarization adjoints preserve the complex span of the integral
commutant. Its polarized projector therefore preserves all trace
pairings against the commutant. The determinant of the trace Gram
matrix clears it for any complex basis of integral endomorphisms.
-/

namespace ZilberPink.Coordinates.HodgeCommutant

open Set Matrix EndHodge GradingProjector
open private Intrinsic.integral_mul from ZilberPink.PointBounds.TensorTests
noncomputable section
variable {r n : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
local notation "E" => r*r
local notation "J" => (r*r)*(r*r)
local notation "G" => pointGroup w a B
local notation "H" => Submodule.span ℂ (pack '' integralCommutant G)

def gram (Y : Fin n → Mat E) : Mat n := fun i j => (Y i * Y j).trace

private theorem trace_fixed (hB : Polarized w a Q B) (P : Projector (form (form Q)) H)
    {Y : Mat E} (hy : Y ∈ integralCommutant G) : P.val.transpose.mulVec (pack Y.transpose) = pack Y.transpose := by
  let R := form Q
  let N := R.map (algebraMap ℚ ℂ)
  let X := N⁻¹ * Y.transpose * N
  have h := EndHodge.polarized hB
  have hn : IsUnit N.det := h.form_unit
  have he : N * X = Y.transpose * N := by
    unfold X
    rw [←mul_assoc, ←mul_assoc, mul_nonsing_inv _ hn, one_mul]
  have hc (T) (ht : T ∈ G) : action T * X = X * action T := by
    let U := action T
    have hu : U ∈ pointGroup 0 (label a) (action B) :=
      (image_pointGroup w a hB.basis).le ⟨T, ht, rfl⟩
    obtain ⟨hi, he'⟩ := h.pointGroup_le_isometries rfl hu
    have hj : IsUnit U.transpose.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hi
    have hm : U.transpose * Y.transpose = Y.transpose * U.transpose := by
      rw [←transpose_mul, ←transpose_mul, hy.2 T ht]
    have hd : U.transpose * N * U = N := he'
    apply (((isUnit_iff_isUnit_det _).mpr hj).mul ((isUnit_iff_isUnit_det _).mpr hn)).mul_left_cancel
    change (U.transpose*N)*(U*X) = (U.transpose*N)*(X*U)
    rw [←mul_assoc, hd, he, ←mul_assoc, mul_assoc U.transpose N X, he, ←mul_assoc U.transpose, hm,
      mul_assoc Y.transpose, mul_assoc Y.transpose, hd]
  have hx : pack X ∈ H := by
    obtain ⟨b, hb, hb'⟩ := FixedSpan.clear (v:=N⁻¹) (by
      unfold N
      rw [←EndHodge.map_inv _ h.nondegenerate]
      exact fun i j => ⟨_, rfl⟩)
    obtain ⟨c, hc', hc''⟩ := FixedSpan.clear (v:=N) (fun i j => ⟨_, rfl⟩)
    have ht : FixedSpan.Integral Y.transpose := fun i j => hy.1 j i
    have hX : (b*c) • X ∈ integralCommutant G := by
      refine ⟨?_, fun T hT => by rw [mul_smul_comm, smul_mul_assoc, hc T hT]⟩
      simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm] using
        Intrinsic.integral_mul (Intrinsic.integral_mul hb' ht) hc''
    have hv : (b*c) • pack X ∈ H := Submodule.subset_span ⟨_, hX, rfl⟩
    simpa only [inv_smul_smul₀ (mul_ne_zero hb hc')] using (H).smul_mem (b*c)⁻¹ hv
  have hv : ((form R).map (algebraMap ℚ ℂ)).mulVec (pack X) = pack Y.transpose := by
    rw [form_map h.nondegenerate]
    apply (unpackEquiv E).injective
    change unpack ((pair N N⁻¹).mulVec (pack X)) = unpack (pack Y.transpose)
    rw [unpack_mulVec, unpack_pack, unpack_pack, he, mul_assoc, mul_nonsing_inv _ hn, mul_one]
  rw [←hv, mulVec_mulVec, ←P.adj, ←mulVec_mulVec, P.fixes _ hx]

private theorem integral_adjugate {T : Mat n} (h : FixedSpan.Integral T) :
    FixedSpan.Integral T.adjugate := by
  choose X hx using h
  let A : Matrix (Fin n) (Fin n) ℤ := X
  have ha : (Int.castRingHom ℂ).mapMatrix A = T := Matrix.ext hx
  rw [←ha, ←RingHom.map_adjugate]
  exact fun i j => ⟨_, rfl⟩

/-- The basis need not generate the saturated lattice. -/
theorem gram_clears (hB : Polarized w a Q B) (Y : Fin n → Mat E)
    (hy : ∀ i, Y i ∈ integralCommutant G) (hi : LinearIndependent ℂ Y)
    (hs : integralCommutant G ⊆ Submodule.span ℂ (range Y)) (P : Projector (form (form Q)) H) :
    (gram Y).det ≠ 0 ∧ FixedSpan.Integral ((gram Y).det • P.val) := by
  let A : Matrix (Fin J) (Fin n) ℂ := fun j i => pack (Y i) j
  let R : Matrix (Fin n) (Fin J) ℂ := fun i j => pack (Y i).transpose j
  have ha : FixedSpan.Integral A := fun j i => (hy i).1 _ _
  have hr : FixedSpan.Integral R := fun i j => (hy i).1 _ _
  have hg : R * A = gram Y := by
    ext i j
    change pack (Y i).transpose ⬝ᵥ pack (Y j) = (Y i * Y j).trace
    rw [dotProduct_comm, pack_trace, trace_mul_comm]
  have hp : R * P.val = R := by
    ext i j
    change pack (Y i).transpose ⬝ᵥ P.val.col j = _
    rw [dotProduct_comm]
    exact congrFun (trace_fixed hB P (hy i)) j
  have hA : H ≤ A.mulVecLin.range := by
    let f := (unpackEquiv E).symm.toLinearMap
    rw [range_mulVecLin, show A.col = f ∘ Y from rfl, range_comp, ←Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨U, hU, rfl⟩
    exact ⟨U, hs hU, rfl⟩
  have hcol (j) : ∃ x, A.mulVec x = P.val.col j := by
    rw [←mulVec_single_one]
    exact hA (P.lands _)
  choose x hx using hcol
  let Z : Matrix (Fin n) (Fin J) ℂ := fun i j => x j i
  have hz : A * Z = P.val := Matrix.ext fun i j => congrFun (hx j) i
  have he : R = gram Y * Z := by rw [←hg, Matrix.mul_assoc, hz, hp]
  let f : Mat E →ₗ[ℂ] Vec J :=
    { toFun := fun X => pack X.transpose, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro X U h
    apply transpose_injective
    exact (unpackEquiv E).symm.injective h
  have hu : Function.Injective R.transpose.mulVec :=
    mulVec_injective_iff.mpr (hi.map' f (LinearMap.ker_eq_bot.mpr hf))
  have hv : Function.Injective (gram Y).transpose.mulVec := by
    intro u v h
    apply hu
    rw [he, transpose_mul, ←mulVec_mulVec, ←mulVec_mulVec, h]
  have hd := ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hv)).ne_zero
  rw [det_transpose] at hd
  refine ⟨hd, ?_⟩
  have h : A * ((gram Y).adjugate * R) = (gram Y).det • P.val := by
    rw [he, ←Matrix.mul_assoc (gram Y).adjugate, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hz]
  rw [←h, ←hg]
  exact Intrinsic.integral_mul ha (Intrinsic.integral_mul (integral_adjugate (Intrinsic.integral_mul hr ha)) hr)

end
end ZilberPink.Coordinates.HodgeCommutant

/-! # The integral commutant and its trace discriminant -/

namespace ZilberPink.Coordinates.HodgeCommutant

open Matrix EndHodge Set Module
noncomputable section
variable {r n m : ℕ}
private abbrev I (r : ℕ) := Fin (r*r) × Fin (r*r)

private def liftEntry : (I r → ℤ) →ₗ[ℤ] Mat (r*r) where
  toFun v i j := v (i, j)
  map_add' _ _ := Matrix.ext fun _ _ => Int.cast_add _ _
  map_smul' _ _ := by ext; simp

private def lattice (G : Set (Mat r)) : Submodule ℤ (I r → ℤ) where
  carrier := {v | ∀ T ∈ G, action T * liftEntry v = liftEntry v * action T}
  zero_mem' _ _ := by simp
  add_mem' hx hy T hT := by rw [map_add, add_mul, mul_add, hx T hT, hy T hT]
  smul_mem' c _ hx T hT := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hx T hT]

theorem integral_basis (G : Set (Mat r)) :
    ∃ n ≤ r*r*(r*r), ∃ Y : Fin n → Mat (r*r),
      (∀ i, Y i ∈ integralCommutant G) ∧ LinearIndependent ℂ Y ∧
      integralCommutant G ⊆ Submodule.span ℤ (range Y) ∧ integralCommutant G ⊆ Submodule.span ℂ (range Y) := by
  let L := lattice G
  let b := finBasis ℤ L
  let f := liftEntry.comp L.subtype
  let Y := f ∘ b
  have hi : LinearIndependent ℂ Y := by
    have h := b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hc := (linearIndependent_algebraMap_comp_iff (S := ℂ)).mpr h
    let e := (Stack.flatten (I := Fin (r*r))).symm
    exact hc.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hn : finrank ℤ L ≤ r*r*(r*r) := by simpa [Mat, finrank_matrix] using hi.fintype_card_le_finrank
  have hY (i) : Y i ∈ integralCommutant G := ⟨fun j k => ⟨(b i).val (j, k), rfl⟩, (b i).property⟩
  have hs : integralCommutant G ⊆ Submodule.span ℤ (range Y) := by
    change integralCommutant G ⊆ Submodule.span ℤ (range (f ∘ b))
    rw [range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map]
    rintro T ⟨ht, hc⟩
    choose A hA using ht
    let v : I r → ℤ := fun i => A i.1 i.2
    have he : liftEntry v = T := Matrix.ext hA
    have hv : v ∈ L := fun U hU => by rw [he]; exact hc U hU
    exact ⟨⟨v, hv⟩, he⟩
  have hle : Submodule.span ℤ (range Y) ≤ (Submodule.span ℂ (range Y)).restrictScalars ℤ :=
    Submodule.span_le.mpr Submodule.subset_span
  exact ⟨_, hn, Y, hY, hi, hs, fun _ ht => hle (hs ht)⟩

theorem gram_integral {Y : Fin n → Mat (r*r)} (hy : ∀ i, FixedSpan.Integral (Y i)) :
    ∃ b : ℤ, (b:ℂ) = (gram Y).det := by
  choose A hA using hy
  let X : Fin n → Matrix (Fin (r*r)) (Fin (r*r)) ℤ := A
  let T : Matrix (Fin n) (Fin n) ℤ := fun i j => (X i * X j).trace
  let f := Int.castRingHom ℂ
  have he : f.mapMatrix T = gram Y := by
    ext i j
    change (((X i * X j).trace:ℤ):ℂ) = (Y i * Y j).trace
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, X, hA]
  exact ⟨T.det, (f.map_det T).trans (congrArg det he)⟩

private theorem gram_change (Y Z : Fin n → Mat (r*r)) (A : Mat n)
    (h : ∀ i, ∑ j, A j i • Y j = Z i) : gram Z = A.transpose * gram Y * A := by
  ext i j
  change (Z i * Z j).trace = ∑ k, (∑ l, A l i * (Y l * Y k).trace)*A k j
  rw [← h i, ← h j, Matrix.mul_sum]
  simp only [Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- An independent family generating the order over the integers minimizes
the absolute trace determinant among complex bases taken from that order. -/
theorem gram_minimal {Y : Fin n → Mat (r*r)} {Z : Fin m → Mat (r*r)}
    (hy : LinearIndependent ℂ Y) (hz : LinearIndependent ℂ Z)
    (hzy : ∀ i, Z i ∈ Submodule.span ℤ (range Y))
    (hyz : ∀ i, Y i ∈ Submodule.span ℂ (range Z)) : ‖(gram Y).det‖ ≤ ‖(gram Z).det‖ := by
  have hle : Submodule.span ℤ (range Y) ≤ (Submodule.span ℂ (range Y)).restrictScalars ℤ :=
    Submodule.span_le.mpr Submodule.subset_span
  have he : Submodule.span ℂ (range Z) = Submodule.span ℂ (range Y) :=
    le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hle (hzy i)))
      (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hyz i))
  have hm : m = n := by
    have h := congrArg (fun S : Submodule ℂ (Mat (r*r)) => finrank ℂ S) he
    simpa only [finrank_span_eq_card hz, finrank_span_eq_card hy, Fintype.card_fin] using h
  subst m
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hzy i)
  let T : Matrix (Fin n) (Fin n) ℤ := fun i j => c j i
  let A := (Int.castRingHom ℂ).mapMatrix T
  have ha (i) : ∑ j, A j i • Y j = Z i := by
    change ∑ j, (c i j:ℂ) • Y j = _
    simpa only [Int.cast_smul_eq_zsmul] using hc i
  let f : (Fin n → ℂ) →ₗ[ℂ] Mat (r*r) := {
    toFun := fun v => ∑ i, v i • Y i
    map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply] }
  have hf : f ∘ A.col = Z := funext ha
  have hind : LinearIndependent ℂ A.col := (hf.symm ▸ hz).of_comp f
  have hA := (isUnit_iff_isUnit_det A).mp (linearIndependent_cols_iff_isUnit.mp hind)
  have ht : (T.det:ℂ) = A.det := (Int.castRingHom ℂ).map_det T
  have hn : T.det ≠ 0 := fun h => hA.ne_zero (by rw [← ht, h, Int.cast_zero])
  have h₁ : 1 ≤ ‖A.det‖ := by
    rw [← ht, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn
  rw [gram_change Y Z A ha, det_mul, det_mul, det_transpose, norm_mul, norm_mul]
  exact (le_mul_of_one_le_left (norm_nonneg _) h₁).trans (le_mul_of_one_le_right (by positivity) h₁)

end
end ZilberPink.Coordinates.HodgeCommutant

/-!
## Bounding the ordinary trace determinant by polarization lengths

Conjugating the endomorphisms into a positive orthonormal frame
preserves the traces. The estimate uses no coordinate bound in
the original integral marking.
-/

namespace ZilberPink.Coordinates.HodgeCommutant
open Matrix EndHodge GradingProjector Set
open private QuadraticLie.frame_bound from ZilberPink.HodgeHeight.Commutant
noncomputable section
variable {r n : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ}
local notation "E" => r*r

private theorem trace_bound (X Y : Mat n) (H : ℕ)
    (hx : ∀ i j, ‖X i j‖ ≤ H) (hy : ∀ i j, ‖Y i j‖ ≤ H) :
    ‖(X*Y).trace‖ ≤ (n*n*H^2:ℕ) := by
  change ‖∑ i, ∑ j, X i j * Y j i‖ ≤ _
  calc
    _ ≤ ∑ i : Fin n, ∑ _j : Fin n, (H:ℝ)*H :=
      norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hx _ _) (hy _ _) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [pow_two, mul_assoc]

private theorem gram_bound (hB : Polarized w a Q B) (Y : Fin n → Mat E) (H : ℕ)
    (hy : ∀ i, Y i ∈ integralCommutant (pointGroup w a B))
    (hh : ∀ i, (pairing (form (form Q)) (pack (Y i)) (pack (Y i))).re ≤ (H:ℝ)^2) :
    ‖(show Mat n from fun i j => (Y i * Y j).trace).det‖ ≤ (n.factorial * ((E*E)*H^2)^n : ℕ) := by
  obtain ⟨T, ht, _, _, he⟩ := Intrinsic.frame (EndHodge.polarized hB)
  rw [←action_torusOperator w a hB.basis Complex.I_ne_zero] at he
  let G := rational_pointGroup w a B hB.basis
  let Z := fun i => T * Y i * T⁻¹
  have hu (i) : ∀ s t, ‖Z i s t‖ ≤ H := by
    have hw := fixed G (hy i)
      (torus_le_pointGroup w a B (torusOperator_mem w a B hB.basis Complex.I_ne_zero))
    have h := QuadraticLie.frame_bound _ _ _ he
      (show Tensor.IntegralVec (pack (Y i)) from fun j => (hy i).1 _ _) hw (hh i)
    have hZ : Z i = unpack ((action T).mulVec (pack (Y i))) := by
      simp only [Z, action, unpack_mulVec, unpack_pack]
    rw [hZ]
    exact fun s t => h (Segre.index s t)
  have hm (i j) : (Y i * Y j).trace = (Z i * Z j).trace := by
    have hl : Z i * Z j = T*(Y i * Y j)*T⁻¹ := by
      simp only [Z, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ ht]
    rw [hl, Matrix.trace_mul_comm (T * _) _, Matrix.nonsing_inv_mul_cancel_left _ _ ht]
  have h' := JointCusp.StepFrame.det_bound (P:=fun i j => (Y i * Y j).trace)
    (fun i j => (congrArg norm (hm i j)).le.trans (trace_bound _ _ H (hu i) (hu j)))
  simpa only [Fintype.card_perm, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow] using h'

/-- An independent spanning family of integral vectors suffices
for the upper bound. It need not generate the integral lattice. -/
theorem SpansAt.small_determinant (hB : Polarized w a Q B) {H : ℕ}
    (h : SpansAt Q (pointGroup w a B) H) :
    ∃ (n : ℕ) (Y : Fin n → Mat E), (∀ i, Y i ∈ integralCommutant (pointGroup w a B)) ∧
      LinearIndependent ℂ Y ∧ integralCommutant (pointGroup w a B) ⊆ Submodule.span ℂ (range Y) ∧
      ‖(show Mat n from fun i j => (Y i * Y j).trace).det‖ ≤
        ((E*E).factorial * (1+E*E)^(E*E) * (1+H)^(2*(E*E)) : ℕ) := by
  classical
  obtain ⟨n, hn, Y, hy, hh, hs⟩ := h
  obtain ⟨s, hsub, he, hi⟩ := exists_linearIndependent ℂ (range Y)
  letI := hi.finite
  letI := Fintype.ofFinite s
  let m := Fintype.card s
  let e := (Fintype.equivFin s).symm
  let z := fun i => (e i).val
  have hZ : range z = s := by
    ext v
    exact ⟨fun ⟨i, h'⟩ => h' ▸ (e i).property, fun hv => ⟨e.symm ⟨v, hv⟩, by simp [z]⟩⟩
  have hz (i) : z i ∈ integralCommutant (pointGroup w a B) := by
    obtain ⟨j, hj⟩ := hsub (e i).property
    exact (show Y j = z i from hj) ▸ hy j
  have hl (i) : (pairing (form (form Q)) (pack (z i)) (pack (z i))).re ≤ (H:ℝ)^2 := by
    obtain ⟨j, hj⟩ := hsub (e i).property
    exact (show Y j = z i from hj) ▸ hh j
  let N := E*E
  have hm : m ≤ N := by simpa [m, N, Mat, Module.finrank_matrix] using hi.fintype_card_le_finrank
  refine ⟨m, z, hz, hi.comp e e.injective, by rwa [hZ, he], (gram_bound hB z H hz hl).trans ?_⟩
  apply Nat.cast_le.mpr
  change m.factorial * (N*H^2)^m ≤ N.factorial * (1+N)^N * (1+H)^(2*N)
  rw [mul_assoc N.factorial, pow_mul (1+H), ←mul_pow]
  exact Nat.mul_le_mul (Nat.factorial_le hm) ((Nat.pow_le_pow_left
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (show H ≤ 1+H by omega) _)) _).trans
    (Nat.pow_le_pow_right (by positivity) hm))

end
end ZilberPink.Coordinates.HodgeCommutant
