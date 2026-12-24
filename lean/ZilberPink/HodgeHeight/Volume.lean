import ZilberPink.HodgeHeight.Spectrum
import ZilberPink.ABTIntegral
import ZilberPink.Isolation.Theorem
import ZilberPink.PointBounds.Height

/-! # Degree-two polynomial volumes and Hodge height -/

/-!
## Short integral generators of a rational linear preimage

Adjoin one variable per independent target generator. The preimage
is the projection of the kernel of these augmented integer equations.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open Matrix Set EndHodge GradingProjector
noncomputable section
variable {r s t : ℕ}

private abbrev I (r : ℕ) := Fin r × Fin r
private abbrev ZMat (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
private abbrev cx (X : ZMat r) := X.map (Int.castRingHom ℂ)

private def proj : ((I r ⊕ Fin t) → ℂ) →ₗ[ℂ] Mat r where
  toFun z i j := z (.inl (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def equations (A : Matrix (I s) (I r) ℤ) (T : Fin t → ZMat s) :
    Matrix (I s) (I r ⊕ Fin t) ℤ := fun i => Sum.elim (A i) (fun j => -T j i.1 i.2)

variable (F : Mat r →ₗ[ℂ] Mat s) (A : Matrix (I s) (I r) ℤ) (a : ℂ)
    (hA : ∀ i j, (A i j : ℂ) = a * F (single j.1 j.2 1) i.1 i.2)

include hA in
private theorem coordinates (X : Mat r) (i : I s) :
    ∑ j, (A i j : ℂ) * X j.1 j.2 = a * F X i.1 i.2 := by
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [Fintype.sum_prod_type, map_sum, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hA, show single j k (X j k) = X j k • single j k (1:ℂ) by
    rw [smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]
  ring

include hA in
private theorem kernel_iff (T : Fin t → ZMat s) (z : I r ⊕ Fin t → ℂ) :
    z ∈ IntegerKernel.kernel (equations A T) ↔
      a • F (proj z) = ∑ i, z (.inr i) • cx (T i) := by
  let B := (equations A T).map (Int.castRingHom ℂ)
  have he (i : I s) : B.mulVec z i =
      (a • F (proj z) - ∑ j, z (.inr j) • cx (T j)) i.1 i.2 := by
    rw [mulVec, dotProduct, Fintype.sum_sum_type]
    change (∑ j, (A i j:ℂ) * proj z j.1 j.2) + (∑ j, ((-T j i.1 i.2:ℤ):ℂ) * z (.inr j)) = _
    rw [coordinates F A a hA]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Int.cast_neg,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change B.mulVec z = 0 ↔ _
  rw [← sub_eq_zero (a := a • F (proj z))]
  exact ⟨fun h => Matrix.ext fun i j => (he (i, j)).symm.trans (congrFun h _),
    fun h => funext fun i => by rw [he, h]; rfl⟩

include hA in
private theorem projected_kernel (ha : a ≠ 0) (T : Fin t → ZMat s) :
    (proj.comp (IntegerKernel.kernel (equations A T)).subtype).range =
      (Submodule.span ℂ (range (fun i => cx (T i)))).comap F := by
  let L := Submodule.span ℂ (range (fun i => cx (T i)))
  ext X
  change _ ↔ F X ∈ L
  rw [← L.smul_mem_iff ha]
  constructor
  · rintro ⟨z, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
      ⟨fun i => z.val (.inr i), ((kernel_iff F A a hA T z.val).mp z.property).symm⟩
  intro h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  let z := Sum.elim (fun i : I r => X i.1 i.2) c
  exact ⟨⟨z, (kernel_iff F A a hA T z).mpr hc.symm⟩, rfl⟩

/-- A fixed rational linear map admits a polynomial bound for integral
generators of the preimage, independent of the number of input generators. -/
theorem short_comap (hf : ∀ i j k l, ∃ q : ℚ, (q:ℂ) = F (single i j 1) k l) :
    ∃ C e : ℕ, ∀ (J : Type) (U : J → Matrix (Fin s) (Fin s) ℤ) (H : ℕ),
      (∀ i j k, ‖(U i j k : ℂ)‖ ≤ H) →
      ∃ (n : ℕ) (V : Fin n → Matrix (Fin r) (Fin r) ℤ),
        Submodule.span ℂ (range (fun i => (V i).map (Int.castRingHom ℂ))) =
          (Submodule.span ℂ (range (fun i => (U i).map (Int.castRingHom ℂ)))).comap F ∧
        ∀ i j k, ‖(V i j k : ℂ)‖ ≤ (C*(1+H)^e : ℕ) := by
  let M : Matrix (I s) (I r) ℂ := fun i j => F (single j.1 j.2 1) i.1 i.2
  obtain ⟨a, ha, he⟩ := FixedSpan.clear (v := M) (fun i j => hf j.1 j.2 i.1 i.2)
  choose A hA using he
  obtain ⟨B, hB⟩ := Finite.exists_le (fun ij : I s × I r => (A ij.1 ij.2).natAbs)
  let m := r*r+s*s
  let e := 3^m
  let C := ((1+2*m)*(1+B))^e
  refine ⟨C, e, fun J U H hH => ?_⟩
  let L := Submodule.span ℂ (range (fun i => cx (U i)))
  let t := Module.finrank ℂ L
  obtain ⟨u, hu, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range (fun i => cx (U i)))
  choose p hp using hu
  let T : Fin t → ZMat s := U ∘ p
  have hT : Submodule.span ℂ (range (fun i => cx (T i))) = L := by
    rw [show (fun i => cx (T i)) = u from funext hp, hspan]
  have ht : t ≤ s*s := by simpa [t, Mat, Module.finrank_matrix] using L.finrank_le
  let R := equations A T
  have hR (i j) : |(R i j : ℝ)| ≤ (B:ℝ)+H := by
    rcases j with j | j
    · have h : ((A i j).natAbs:ℝ) ≤ B := Nat.cast_le.mpr (hB (i, j))
      change |(A i j:ℝ)| ≤ _
      simpa only [Nat.cast_natAbs, Int.cast_abs] using h.trans (le_add_of_nonneg_right (Nat.cast_nonneg H))
    change |((-U (p j) i.1 i.2:ℤ):ℝ)| ≤ _
    rw [Int.cast_neg, abs_neg, ← Complex.norm_intCast]
    exact (hH _ _ _).trans (le_add_of_nonneg_left (Nat.cast_nonneg B))
  let K := IntegerKernel.kernel R
  let g := proj.comp K.subtype
  obtain ⟨b, v, hv, hv'⟩ := IntegerKernel.bounded_basis R _ (by positivity) hR
  let V : Fin (Module.finrank ℂ K) → ZMat r := fun i j k => v i (.inl (j, k))
  have hV : (fun i => cx (V i)) = g ∘ b :=
    funext fun i => Matrix.ext fun j k => (hv i (.inl (j, k))).symm
  refine ⟨_, V, ?_, fun i j k => ?_⟩
  · change Submodule.span ℂ (range (fun i => cx (V i))) = L.comap F
    rw [hV, range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map,
      projected_kernel F A a hA ha T, hT]
  let l := Fintype.card (I r ⊕ Fin t)
  have hl : l ≤ m := by simpa [l, m] using Nat.add_le_add_left ht (r*r)
  rw [Complex.norm_intCast]
  refine (hv' i (.inl (j, k))).trans ?_
  have hl' : (l : ℝ) ≤ m := Nat.cast_le.mpr hl
  have hb : 1 + ((B:ℝ)+H) ≤ (1+B)*(1+H) := by nlinarith
  have hx : 1 ≤ (1+2*(m:ℝ)) * ((1+B)*(1+H)) := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  calc
    _ ≤ ((1+2*(m:ℝ))*((1+B)*(1+H)))^(3^l:ℕ) := by gcongr
    _ ≤ ((1+2*(m:ℝ))*((1+B)*(1+H)))^e :=
      pow_le_pow_right₀ hx (Nat.pow_le_pow_right (by decide) hl)
    _ = (C*(1+H)^e:ℕ) := by simp only [C, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, mul_pow, mul_assoc]

private theorem rational_ad (i j : Fin r) (k l : Fin (r*r)) :
    ∃ q : ℚ, (q:ℂ) = ad (single i j 1) k l := by
  let f := algebraMap ℚ ℂ
  let X : Matrix (Fin r) (Fin r) ℚ := single i j 1
  have he : X.map f = single i j 1 := by
    ext
    simp [X, single, apply_ite]
  have hh : (pair X 1 - pair 1 X).map f = ad (single i j 1) := by
    rw [Matrix.map_sub _ f.map_sub, pair_map, pair_map, Matrix.map_one _ f.map_zero f.map_one, he]
    rfl
  exact ⟨_, congrArg (fun T => T k l) hh⟩

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## Short generators for the span of the conjugation actions

For a similitude of the polarization the action on endomorphisms,
up to a nonzero scalar, is a fixed linear image of its tensor square.
Maximal minors of the volume-test columns yield short integral
generators without any assumption that quadrics define the group.
-/

namespace ZilberPink.Coordinates.QuadraticLie
open Set Module EndHodge GradingProjector
open private span_normalized from ZilberPink.Plucker
noncomputable section

variable {r : ℕ}
private abbrev Idx (r : ℕ) := Tensor.Slot r 2 × Tensor.Slot r 2

private theorem span_scaled {I E : Type} [AddCommGroup E] [Module ℂ E] {X : Set I} {f g : I → E}
    (h : ∀ x ∈ X, ∃ c : ℂ, c ≠ 0 ∧ f x = c • g x) :
    Submodule.span ℂ (f '' X) = Submodule.span ℂ (g '' X) := by
  apply le_antisymm <;> refine Submodule.span_le.mpr ?_ <;> rintro _ ⟨x, hx, rfl⟩
  · obtain ⟨c, _, he⟩ := h x hx
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  obtain ⟨c, hc, he⟩ := h x hx
  rw [show g x = c⁻¹ • f x by rw [he, inv_smul_smul₀ hc]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

open Jets Tensor DyadicOrbit DyadicOrbit.MatrixRows in
private theorem short_columns {G : Set (Mat r)} {k : ℝ} (hk : 1 < k) (h : VolumeTest G 2 k 1) :
    ∃ (n : ℕ) (T : Matrix (Idx r) (Fin n) ℤ), n ≤ Fintype.card (Idx r) ∧
      Submodule.span ℂ (range (T.map (Int.castRingHom ℂ)).col) =
        Submodule.span ℂ ((Stack.flatten ∘ act 2) '' G) ∧
      ∀ i j, ‖(T i j : ℂ)‖ ≤ k^(4*Fintype.card (Idx r)) := by
  obtain ⟨b, e, hb, he, hv⟩ := h
  let n := finrank ℂ (groupPolynomials G 2)
  let A := hullMatrix G 2 b
  have ha := hullMatrix_independent G 2 b
  have hn : n ≤ Fintype.card (Idx r) := by
    simpa only [Fintype.card_fin, finrank_pi] using ha.fintype_card_le_finrank
  have hm (s : Fin n → Idx r) : ‖Plucker.minors A s‖ ≤ k^(4*Fintype.card (Idx r)) := by
    have h' : ‖Plucker.minors A s‖ ≤ k^(4*1*(n:ℝ)) := by
      rw [hullMatrix_minor]
      apply minor_bound_of_log_volume (EuclideanSpace.basisFun (Fin n) ℂ) b e hk hv
      intro i
      rcases slotOn_cases G 2 (s i) with h | ⟨j, h⟩
      · rw [Function.comp_apply, h, map_zero, norm_zero]; positivity
      rw [Function.comp_apply, h]
      exact he j
    rw [show 4*1*(n:ℝ) = ↑(4*n) by push_cast; ring, Real.rpow_natCast] at h'
    exact h'.trans (pow_le_pow_right₀ hk.le (Nat.mul_le_mul_left 4 hn))
  obtain ⟨s, hs⟩ : ∃ s, Plucker.minors A s ≠ 0 := by
    by_contra! h'
    exact Plucker.minors_ne_zero ha (funext h')
  choose v hv using Plucker.minors_lift (Int.castRingHom ℂ) (hullMatrix_integral G 2 b hb)
  let T : Matrix (Idx r) (Fin n) ℤ := fun i j => v (Function.update s j i)
  have ht (i j) : (T i j : ℂ) = Plucker.minors A (Function.update s j i) := hv _
  refine ⟨n, T, hn, ?_, fun i j => by rw [ht]; exact hm _⟩
  have hnorm : Submodule.span ℂ (range (T.map (Int.castRingHom ℂ)).col) =
      Submodule.span ℂ (range (A * (A.submatrix s id)⁻¹).col) := by
    rw [←image_univ, ←image_univ]
    apply span_scaled
    intro j _
    refine ⟨_, hs, funext fun i => ?_⟩
    change (T i j : ℂ) = Plucker.minors A s * (A * (A.submatrix s id)⁻¹) i j
    rw [ht, Plucker.normalized_entry, mul_div_cancel₀ _ hs]
  rw [hnorm, span_normalized A hs]
  let F := Stack.flatten (I := Slot r 2)
  change _ = Submodule.span ℂ ((F.toLinearMap ∘ act 2) '' G)
  rw [image_comp, ← Submodule.map_span]
  ext y
  obtain ⟨X, rfl⟩ := F.surjective y
  rw [hullMatrix_span]
  exact ⟨fun hx => ⟨X, hx, rfl⟩, fun ⟨Z, hz, he⟩ => F.injective he ▸ hz⟩

private def slot (i : Fin (r*r)) : Tensor.Slot r 2 :=
  ![some (finProdFinEquiv.symm i).1, some (finProdFinEquiv.symm i).2]

private def block {R : Type} (f : Idx r → R) : Matrix (Fin (r*r)) (Fin (r*r)) R :=
  fun i j => f (slot i, slot j)

private def project (U V : Mat (r*r)) : (Idx r → ℂ) →ₗ[ℂ] Mat (r*r) where
  toFun f := U * block f * V
  map_add' x y := by rw [show block (x+y) = block x + block y from rfl, mul_add, add_mul]
  map_smul' c x := by rw [show block (c • x) = c • block x from rfl, mul_smul_comm, smul_mul_assoc]; rfl

private theorem tensor_block (A : Mat r) : block (Stack.flatten (Tensor.act 2 A)) = pair A A.transpose := by
  ext i j
  obtain ⟨s, t, rfl⟩ := exists_index i
  obtain ⟨u, v, rfl⟩ := exists_index j
  rw [pair_index]
  change Tensor.act 2 A (slot (Segre.index s t)) (slot (Segre.index u v)) = A s u * A t v
  simp [Tensor.act, Tensor.pad, slot, Segre.index, Fin.prod_univ_two]

variable (Q : Matrix (Fin r) (Fin r) ℚ)
local notation "q" => Q.map (algebraMap ℚ ℂ)

private theorem project_similitude (hQ : Q.det ≠ 0) {A : Mat r} (h : A ∈ similitudeGroup Q) :
    ∃ c : ℂ, c ≠ 0 ∧ project (pair 1 q) (pair 1 (q)⁻¹) (Stack.flatten (Tensor.act 2 A)) = c • action A := by
  obtain ⟨ha, c, hc, he⟩ := h
  have hq : IsUnit (q).det := by
    rw [show (q).det = (algebraMap ℚ ℂ) Q.det from ((algebraMap ℚ ℂ).map_det Q).symm]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hQ)
  have ht : (q)⁻¹ * (A.transpose * q) = c • A⁻¹ := by
    calc
      _ = ((q)⁻¹ * (A.transpose * q * A)) * A⁻¹ := by
        simp only [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), mul_one]
      _ = _ := by rw [he, mul_smul_comm, Matrix.nonsing_inv_mul _ hq, smul_mul_assoc, one_mul]
  refine ⟨c, hc, ?_⟩
  change pair 1 q * block _ * pair 1 (q)⁻¹ = _
  rw [tensor_block, EndHodge.pair_mul, EndHodge.pair_mul, one_mul, mul_one, ht]
  ext i j
  obtain ⟨s, t, rfl⟩ := exists_index i
  obtain ⟨u, v, rfl⟩ := exists_index j
  simp only [pair_index, Matrix.smul_apply, smul_eq_mul, action_index, mul_left_comm]

/-- The bound depends only on the rational form and the rank, and is
valid for every subset of its similitudes passing the volume test. -/
theorem short_action (hQ : Q.det ≠ 0) :
    ∃ C e : ℕ, ∀ {G : Set (Mat r)}, G ⊆ similitudeGroup Q →
      ∀ {k : ℝ}, 1 < k → Jets.VolumeTest G 2 k 1 →
      ∃ (n : ℕ) (T : Fin n → Matrix (Fin (r*r)) (Fin (r*r)) ℤ),
        Submodule.span ℂ (range (fun i => (T i).map (Int.castRingHom ℂ))) = actionSpan G ∧
        ∀ i j t, ‖(T i j t : ℂ)‖ ≤ C*k^e := by
  obtain ⟨c, U, hc, hU⟩ := RationalAdvance.clear_form (pair 1 Q)
  obtain ⟨d, V, hd, hV⟩ := RationalAdvance.clear_form (pair 1 Q⁻¹)
  let f := Int.castRingHom ℂ
  let L := project (U.map f) (V.map f)
  let F := LinearMap.toContinuousLinearMap (Stack.flatten.toLinearMap.comp L)
  obtain ⟨C, hC⟩ := exists_nat_ge ‖F‖
  refine ⟨C, 4*Fintype.card (Idx r), fun {G} hG {k} hk hv => ?_⟩
  obtain ⟨n, A, _, ha, hsize⟩ := short_columns hk hv
  let T := fun i => U * block (A.col i) * V
  have he (i) : (T i).map f = L ((A.map f).col i) := by
    change (U * block (A.col i) * V).map f = _
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  refine ⟨n, T, ?_, fun i j t => ?_⟩
  · rw [show (fun i => (T i).map (Int.castRingHom ℂ)) = L ∘ (A.map f).col from funext he,
      range_comp, ← Submodule.map_span, ha, Submodule.map_span, ←image_comp]
    apply span_scaled
    intro B hB
    obtain ⟨b, hb, heq⟩ := project_similitude Q hQ (hG hB)
    refine ⟨c*d*b, mul_ne_zero (mul_ne_zero hc hd) hb, ?_⟩
    change U.map f * block _ * V.map f = _
    rw [hU, hV, pair_map, pair_map, EndHodge.map_inv _ hQ, Matrix.map_one _ (map_zero _) (map_one _),
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    change (c*d) • project (pair 1 q) (pair 1 (q)⁻¹) (Stack.flatten (Tensor.act 2 B)) = _
    rw [heq, smul_smul]
  change ‖(T i).map f j t‖ ≤ _
  rw [he]
  have hb : ‖(A.map f).col i‖ ≤ k^(4*Fintype.card (Idx r)) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => hsize j i
  exact ((norm_le_pi_norm (F ((A.map f).col i)) (j, t)).trans (F.le_opNorm _)).trans
    (mul_le_mul hC hb (norm_nonneg _) (Nat.cast_nonneg _))

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## A quadratic volume test in any integral marking

The marking can vary from point to point. A fixed reference
polarization suffices for a common polynomial denominator bound.
-/

namespace ZilberPink.Coordinates

open EndHodge Matrix Set GradingProjector
noncomputable section
variable {r : ℕ}

namespace Variation

variable {A : ModelObj} (V : Variation A.M r)

def QuadraticVolumeAt (z x : A.X) (k : ℝ) : Prop :=
  ∃ (B : Mat r) (e : RationalChange r), Polarized V.weight V.label (V.Q z) B ∧ e.integral ∧
    (∀ u v, pairing (V.Q x) (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q z) u v) ∧
    (∀ p, e.l.mulVec '' step V.label B p = step V.label (V.H x x) p) ∧
    Jets.VolumeTest (pointGroup V.weight V.label B) 2 k 1

theorem quadraticVolumeAt_of_path {z x : A.X} (γ : Path (A.M.point x) (A.M.point z)) {k : ℝ}
    (hv : Jets.VolumeTest (pointGroup V.weight V.label (V.transportedFrame γ).val) 2 k 1) :
    V.QuadraticVolumeAt (A := A) z x k := by
  let e := V.transportChange γ
  have hi := V.transportChange_integral γ
  refine ⟨_, e.reverse, V.polarized_transportedFrame γ, ⟨hi.2, hi.1⟩, ?_,
    fun p => e.reverse_image (columnSpace_mul _ _ _).symm, hv⟩
  intro u v
  change pairing (V.Q x) (e.v.mulVec u) (e.v.mulVec v) = _
  have hp : ∀ u v, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q x) u v :=
    V.transportChange_isometry γ
  rw [← hp, mulVec_mulVec, mulVec_mulVec, e.lv, one_mulVec, one_mulVec]

end Variation
end
end ZilberPink.Coordinates

/-! # Volume tests at large scales for a fixed rational group -/

namespace ZilberPink.Coordinates.Jets

open Module DyadicOrbit.MatrixRows
noncomputable section
variable {r : ℕ} {G : Set (Mat r)} {d : ℕ}

theorem VolumeTest.mono_scale {k K C : ℝ} (h : VolumeTest G d k C)
    (hk : 1 < k) (hle : k ≤ K) (hC : 0 ≤ C) : VolumeTest G d K C := by
  obtain ⟨b, e, hb, he, hv⟩ := h
  refine ⟨b, e, hb, fun i => (he i).trans (Real.rpow_le_rpow (by linarith) hle hC), ?_⟩
  unfold quotientLogVolume at hv ⊢
  apply (le_div_iff₀ (Real.log_pos (hk.trans_le hle))).mpr
  refine le_trans ?_ ((le_div_iff₀ (Real.log_pos hk)).mp hv)
  exact mul_le_mul_of_nonpos_left (Real.log_le_log (by linarith) hle) (neg_nonpos.mpr (by positivity))

/-- The threshold depends on the group and the degree. -/
theorem exists_volumeTest (G : Set (Mat r)) (d : ℕ) (hG : RationalGroup G) :
    ∃ K : ℝ, 1 < K ∧ VolumeTest G d K 1 := by
  obtain ⟨b, hb, _⟩ := exists_integral_basis G d hG
  let u := (EuclideanSpace.basisFun (Fin (finrank ℂ (groupPolynomials G d))) ℂ).toBasis
  let e : PolynomialGauge G d := b.equiv u (Equiv.refl _)
  have hu : b.map e = u := by
    apply DFunLike.ext
    intro i
    simp [e]
  obtain ⟨A, hA⟩ := (Set.finite_range (fun i => ‖e (monomialOn G d i)‖)).bddAbove
  refine ⟨max 2 A, lt_of_lt_of_le (by norm_num) (le_max_left _ _), b, e, hb, ?_, ?_⟩
  · intro i
    rw [Real.rpow_one]
    exact (hA (Set.mem_range_self i)).trans (le_max_right _ _)
  unfold quotientLogVolume
  rw [hu]
  change _ ≤ Real.log ‖u.det u‖ / _
  rw [u.det_self, norm_one, Real.log_one, zero_div]
  exact neg_nonpos.mpr (by positivity)

end
end ZilberPink.Coordinates.Jets

/-!
## Intrinsic Hodge height from degree-two polynomial volume

For each variation and fixed rational polarization the constants
are uniform in the input subvariety and the integral marking.
One fiber of maximal group dimension suffices.
-/

namespace ZilberPink.Coordinates
open Tensor Set Matrix
noncomputable section

namespace QuadraticLie

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)

theorem basisHeight_of_volume :
    ∃ C e : ℕ, ∀ {B k}, Polarized w a Q B → 1 < k → Jets.VolumeTest (pointGroup w a B) 2 k 1 →
      (pointBasisHeight w a B : ℝ) ≤ C*k^e := by
  by_cases hQ : Q.det = 0
  · exact ⟨0, 0, fun {_ _} h => (h.nondegenerate hQ).elim⟩
  obtain ⟨P, b, hv⟩ := short_action Q hQ
  obtain ⟨D, d, hs⟩ := short_comap (ad (r := r)) rational_ad
  obtain ⟨C, e, ht⟩ := pointBasisHeight_bound r w a
  refine ⟨C*(1+D*(P+2)^d)^e, b*d*e, fun {B k} hB hk h => ?_⟩
  obtain ⟨n, T, hT, hsize⟩ := hv (pointGroup_le_similitudeGroup hB) hk h
  let H := ⌈(P:ℝ)*k^b⌉₊
  obtain ⟨m, U, hU, hl⟩ := hs (Fin n) T H (fun i j t => (hsize i j t).trans (Nat.le_ceil _))
  rw [hT] at hU
  have h₁ := ht hB m U hU _ hl
  have h₂ : 1 + (H:ℝ) ≤ (P+2)*k^b := by
    have h' : (H:ℝ) < P*k^b+1 := Nat.ceil_lt_add_one (by positivity)
    have ht' : 1 ≤ k^b := one_le_pow₀ hk.le
    linarith
  calc
    _ ≤ (C:ℝ) * (1 + D*(1+(H:ℝ))^d)^e := by exact_mod_cast h₁
    _ ≤ (C:ℝ) * (k^(b*d) + D*((P+2)*k^b)^d)^e := by
      gcongr
      exact one_le_pow₀ hk.le
    _ = _ := by
      push_cast
      rw [mul_pow, ← pow_mul, show k^(b*d) + D*((P+2)^d*k^(b*d)) =
        (1 + D*(P+2)^d) * k^(b*d) by ring, mul_pow, ← pow_mul]
      simp only [mul_assoc]
end QuadraticLie

namespace Jets.VolumeTest
open DyadicOrbit.MatrixRows

/-- Absorb the exponent into the scale without changing the basis
or the Euclidean gauge. -/
theorem rescale {r : ℕ} {G : Set (Mat r)} {l m : ℕ} {k C : ℝ}
    (h : Jets.VolumeTest G l k C) (hk : 1 < k) (hm : 0 < m) (hc : C ≤ m) :
    Jets.VolumeTest G l (k^m) 1 := by
  obtain ⟨b, e, hb, he, hv⟩ := h
  refine ⟨b, e, hb, fun i => (he i).trans ?_, ?_⟩
  · rw [Real.rpow_one, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk.le hc
  unfold quotientLogVolume at hv ⊢
  have ht := (le_div_iff₀ (Real.log_pos hk)).mp hv
  apply (le_div_iff₀ (Real.log_pos (one_lt_pow₀ hk hm.ne'))).mpr
  rw [Real.log_pow]
  refine le_trans ?_ ht
  let q : ℝ := Module.finrank ℂ (groupPolynomials G l)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  change -(3*1*q) * ((m:ℝ)*Real.log k) ≤ -(3*C*q)*Real.log k
  rw [← mul_assoc, show -(3*1*q)*(m:ℝ) = -(3*(m:ℝ)*q) by ring]
  gcongr
  exact (Real.log_pos hk).le

end Jets.VolumeTest

namespace Variation
variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

/-- Only the fiber corresponding to a maximum of the group dimension
needs a degree-two volume test. -/
theorem quadratic_intrinsic (z : A.X) :
    ∃ C e : ℕ, ∀ {Z : Subvariety A.X} {x : A.X}, x ∈ (Z : Set A.X) → V.dimPointLie x = V.data.g Z →
      ∀ {k : ℝ}, 1 < k → V.QuadraticVolumeAt (A := A) z x k →
        (V.intrinsicHeight Z : ℝ) ≤ C*k^e := by
  obtain ⟨C, m, h⟩ := QuadraticLie.basisHeight_of_volume V.weight V.label (V.Q z)
  obtain ⟨D, _, hd⟩ := lengthBound_of_pointBasisHeight V.weight V.label (V.Q z)
  refine ⟨D*C, m, ?_⟩
  rintro Z x hx hm k hk ⟨F, e, hF, hi, hQ, hs, hv⟩
  have hp := V.polarized x x (V.covers x)
  have ht := hF.of_rational_isometry hp e hQ
  have he : pointGroup V.weight V.label (e.l * F) = pointGroup V.weight V.label (V.H x x) := by
    rw [← e.pointGroup_eq (e.piece_image_of_step hF hp hs)]
    exact (e.pointGroup_eq (fun p => (columnSpace_mul _ _ _).symm)).symm
  have hh := ((hd F).transport e hi hQ).of_group_eq ht hp he
  have hZ := V.intrinsicHeight_le Z ⟨x, hx, hm, hh⟩
  refine (Nat.cast_le.mpr hZ).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h hF hk hv) (Nat.cast_nonneg _)

/-- The denominator of the projector onto the full Lie algebra obeys
a polynomial bound at the same scale. -/
theorem quadratic_lieDenominator (z : A.X) :
    ∃ C e : ℕ, ∀ {Z : Subvariety A.X} {x : A.X}, x ∈ (Z : Set A.X) → V.dimPointLie x = V.data.g Z →
      ∀ {k : ℝ}, 1 < k → V.QuadraticVolumeAt (A := A) z x k →
        (RationalAdvance.lieDenominator V Z : ℝ) ≤ C*k^e := by
  obtain ⟨C, e, h⟩ := V.quadratic_intrinsic (A := A) z
  obtain ⟨D, hd⟩ := RationalAdvance.lieDenominator_le_intrinsicHeight (B := A) V
  let m := 9*(r*r)
  refine ⟨D*C^m, e*m, fun {Z x} hx hg {k} hk hv => ?_⟩
  have ht := h hx hg hk hv
  calc
    _ ≤ (D:ℝ) * (V.intrinsicHeight Z : ℝ)^m := by exact_mod_cast hd Z
    _ ≤ D * ((C:ℝ)*k^e)^m := by gcongr
    _ = _ := by rw [Nat.cast_mul, Nat.cast_pow, mul_pow, pow_mul k e m, mul_assoc]

end Variation
end
end ZilberPink.Coordinates

/-! # Polynomial intrinsic height along a sequence from quadratic volumes -/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor Jets
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

theorem marked_intrinsic_of_quadratic (i : X) :
    ∃ C e : ℕ, ∀ {Z : Subvariety X} {v : X}, v ∈ (Z : Set X) → v ∈ V.patch i →
      V.dimPointLie v = V.data.g Z → ∀ {k : ℝ}, 1 < k → VolumeTest (V.markedGroup i v) 2 k 1 →
        (V.intrinsicHeight Z : ℝ) ≤ C*k^e := by
  obtain ⟨C, e, h⟩ := QuadraticLie.basisHeight_of_volume V.weight V.label (V.Q i)
  obtain ⟨A, _, hA⟩ := lengthBound_of_pointBasisHeight V.weight V.label (V.Q i)
  refine ⟨A*C, e, fun {Z v} hv hi hg {k} hk hb => ?_⟩
  let f := V.transition (V.covers v) hi
  have hQ := V.isometry v i v (V.covers v) hi
  have hp := V.polarized i v hi
  have hp' := V.polarized v v (V.covers v)
  have he : pointGroup V.weight V.label (f.l * V.H i v) = V.markedGroup v v :=
    (f.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)).symm.trans
      (f.pointGroup_eq (V.compatibility v i v (V.covers v) hi))
  have hl := ((hA _).transport f (V.transition_integral (V.covers v) hi) hQ).of_group_eq
    (hp.of_rational_isometry hp' f hQ) hp' he
  refine (Nat.cast_le.mpr (V.intrinsicHeight_le Z ⟨v, hv, hg, hl⟩)).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h hp hk hb) (Nat.cast_nonneg _)

namespace ArithmeticPatch.Representative

variable {V} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}
    (P : D.Representative I u g y z)

def HasQuadraticVolumeBound : Prop :=
  ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ᶠ a in (I : Filter ℕ), ∃ k : ℝ, 1 < k ∧ k ≤ (u a : ℝ)^c ∧
    VolumeTest (P.jetGroup a) 2 k C

theorem height_of_quadratic (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hs : M.Smooth) (h : P.HasQuadraticVolumeBound) :
    ∃ N : ℕ, ∀ᶠ a in (I : Filter ℕ), V.intrinsicHeight (P.B.Y a) ≤ (u a)^N := by
  obtain ⟨C, c, _, hb⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 C)
  have hp : 0 < m := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hm)
  obtain ⟨A, e, hA⟩ := V.marked_intrinsic_of_quadratic D.i
  refine ⟨c*m*e+1, ?_⟩
  filter_upwards [hb, P.jetGroup_reference hM hu hy hs, hu.2.eventually (eventually_ge_atTop A)]
    with a hvol href hscale
  obtain ⟨v, hv, hi, hg, he⟩ := href
  obtain ⟨k, hk, hle, htest⟩ := hvol
  rw [he] at htest
  have ht := htest.rescale hk hp ((le_max_right _ _).trans hm.le)
  apply (Nat.cast_le (α := ℝ)).mp
  refine (hA hv hi hg (one_lt_pow₀ hk hp.ne') ht).trans ?_
  rw [Nat.cast_pow, pow_succ', pow_mul, pow_mul]
  gcongr

end ArithmeticPatch.Representative
end
end ZilberPink.Coordinates.Variation

/-!
## Degree-two volumes for isolated exceptional points

The test only needs one pair that loses orbit dimension. Both the
pair and the integral marking of its fiber may vary with the point.
The scale must work at every indicated point of the fixed input.
-/

namespace ZilberPink.Coordinates
open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z x : B.X}

theorem Variation.QuadraticVolumeAt.mono {k K : ℝ} (h : V.QuadraticVolumeAt (A := B) z x k)
    (hk : 1 < k) (hle : k ≤ K) : V.QuadraticVolumeAt (A := B) z x K := by
  obtain ⟨F, e, hf, hi, hq, hs, hv⟩ := h
  exact ⟨F, e, hf, hi, hq, hs, hv.mono_scale hk hle zero_le_one⟩

theorem Variation.exists_quadraticVolumeAt (V : Variation B.M r) (z x : B.X) :
    ∃ k : ℝ, 1 < k ∧ V.QuadraticVolumeAt (A := B) z x k := by
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  obtain ⟨k, hk, hv⟩ := Jets.exists_volumeTest _ 2
    (rational_pointGroup V.weight V.label _ (V.polarized_transportedFrame γ).basis)
  exact ⟨k, hk, V.quadraticVolumeAt_of_path γ hv⟩

namespace OrbitLoss
open Classical PairProjector
local notation "W" => WeightedVariation B.M 0

def PairVolume (H : Finset W) (Y : Subvariety B.X) (T : Set B.X) : Prop :=
  ∃ (z : B.X) (k : ℝ), 1 < k ∧ ∀ x ∈ T, ∃ U ∈ H, ∃ V ∈ H,
    (U.plus V).V.pointOrbitRank x < (U.plus V).V.data.a Y ∧
    (U.plus V).V.QuadraticVolumeAt (A := B) z x k

theorem PairVolume.of_finite {H : Finset W} {Y : Subvariety B.X} {T : Set B.X}
    (h : T ⊆ (sum H.toList).V.maximalDropsIn (A := B) Y)
    (ht : T.Finite) : PairVolume (B := B) H Y T := by
  let z := Classical.arbitrary B.X
  have hp (x : B.X) (hx : x ∈ T) : ∃ k : ℝ, 1 < k ∧ ∃ U ∈ H, ∃ V ∈ H,
      (U.plus V).V.pointOrbitRank x < (U.plus V).V.data.a Y ∧
      (U.plus V).V.QuadraticVolumeAt (A := B) z x k := by
    obtain ⟨hy, hl, _⟩ := h hx
    rw [Variation.source_defect_point, Variation.source_defect_sdim] at hl
    have hd : 0 ≤ sdim Y := Int.natCast_nonneg _
    have he : (sum H.toList).V.data.a (point x) < (sum H.toList).V.data.a Y := by
      rw [Variation.domain_point]
      omega
    have hi : point x ≤ Y := singleton_subset_iff.mpr hy
    obtain ⟨U, hu, V, hv, hr⟩ := (PairDrop.lt_iff (B := B) H.toList hi).mp he
    rw [Variation.domain_point] at hr
    obtain ⟨k, hk, hc⟩ := (U.plus V).V.exists_quadraticVolumeAt (B := B) z x
    exact ⟨k, hk, U, Finset.mem_toList.mp hu, V, Finset.mem_toList.mp hv, hr, hc⟩
  letI := ht.to_subtype
  choose k hk hd using fun x : T => hp x x.property
  obtain ⟨K, hK⟩ := Finite.exists_le k
  refine ⟨z, max 2 K, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun x hx => ?_⟩
  let t : T := ⟨x, hx⟩
  obtain ⟨U, hu, V, hv, hr, ht⟩ := hd t
  exact ⟨U, hu, V, hv, hr, ht.mono (hk t) ((hK t).trans (le_max_right _ _))⟩

theorem PairVolume.bound {H : Finset W} {Y : Subvariety B.X} {T : Set B.X}
    (h : PairVolume (B := B) H Y T) : Bound (B := B) H.toList Y T := by
  obtain ⟨z, k, hk, h⟩ := h
  have hb (U V : W) : ∃ N : ℕ, ∀ x, (U.plus V).V.QuadraticVolumeAt (A := B) z x k →
      GradingProjector.Cert (U.plus V).V x N ((U.plus V).V.pointOrbitRank x) := by
    obtain ⟨C, m, hm⟩ := (U.plus V).V.quadratic_lieDenominator (A := B) z
    obtain ⟨N, hN⟩ := exists_nat_ge ((C : ℝ) * k^m)
    refine ⟨N, fun x hx => ?_⟩
    let V' := (U.plus V).V
    have hpt : x ∈ (point x : Set B.X) := rfl
    obtain ⟨y, hy, hg⟩ := (V'.group_isGreatest (point x)).1
    have hd := hm hpt ((show y = x from hy) ▸ hg) hk hx
    have hc := RationalAdvance.cert (B := B) V' hpt
    rw [Variation.domain_point] at hc
    exact hc.mono (Nat.cast_le.mp (hd.trans hN)) le_rfl
  let I := ↥H × ↥H
  choose n hn using fun i : I => hb i.1 i.2
  obtain ⟨N, hN⟩ := Finite.exists_le n
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨U, hu, V, hv, hr, hv'⟩ := h x hx
  let i : ↥H × ↥H := (⟨U, hu⟩, ⟨V, hv⟩)
  have hc : GradingProjector.Cert (U.plus V).V x (n i) ((U.plus V).V.pointOrbitRank x) := hn i x hv'
  exact ⟨U, Finset.mem_toList.mpr hu, V, Finset.mem_toList.mpr hv, hc.mono (hN i) (by omega)⟩

/-- The degree is two at all ranks. Uniformity of the scale on
these sets of isolated points remains open. -/
def IsolatedVolume : Prop := IsolatedFactorTest fun B H Y T => PairVolume (B := B) H Y T

theorem conjecture_iff_quadratic_volume : BKU.Conjecture ↔ IsolatedVolume := by
  constructor
  · intro h B d z H Y hd he hf ha hr hp
    obtain ⟨hi, hl⟩ := isolated_finiteness h B d z H Y hd he hf ha hr hp
    exact ⟨fun hc => PairVolume.of_finite inter_subset_right (hi hc),
      fun hc => PairVolume.of_finite (fun _ hx => hx.1) (hl hc)⟩
  intro h
  apply conjecture_iff_isolated_estimate.mpr
  intro B d z H Y hd he hf ha hr hp
  obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
  exact ⟨fun hc => (hi hc).bound, fun hc => (hl hc).bound⟩

end OrbitLoss
end
end ZilberPink.Coordinates
