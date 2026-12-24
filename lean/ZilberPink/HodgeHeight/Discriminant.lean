import ZilberPink.HodgeHeight.IntegralLattice
import ZilberPink.Isolation.Theorem

/-! # Comparing intrinsic Hodge height with the trace discriminant -/

/-!
## Short integral endomorphisms from the point Lie projector

On the packed commutant the polarization is the positive Weil metric.
A clearing of its projector therefore gives short spanning vectors.
For a point group we obtain the clearing from the full Lie projector.
-/

namespace ZilberPink.Coordinates.HodgeCommutant

open Matrix EndHodge GradingProjector Set Intrinsic CoupledLie QuadraticLie
open scoped Kronecker Matrix.Norms.Elementwise
open private self_adjoint from ZilberPink.PointBounds.Height
open private test apply_test change_test integral_ad test_bound from ZilberPink.HodgeHeight.Commutant
open private commutes_point from ZilberPink.BKUCoupledProjection
open private action_star from ZilberPink.PointBounds.TensorTests
noncomputable section

variable {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
local notation "E" => r*r
local notation "J" => (r*r)*(r*r)
local notation "G" => pointGroup w a B
local notation "H" => Submodule.span ℂ (pack '' integralCommutant (pointGroup w a B))

private theorem span_fixed (hB : Polarized w a Q B) {z : ℂ} (hz : z ≠ 0) {x : Vec J} (hx : x ∈ H) :
    (torusOperator 0 (label (label a)) (action (action B)) z).mulVec x = x := by
  rw [←action_torusOperator 0 _ (action_det_ne hB.basis) hz, ←action_torusOperator w a hB.basis hz]
  induction hx using Submodule.span_induction with
  | zero => exact mulVec_zero _
  | smul c _ _ he => rw [mulVec_smul, he]
  | add _ _ _ _ he hf => rw [mulVec_add, he, hf]
  | mem _ hx =>
    obtain ⟨Y, hy, rfl⟩ := hx
    exact fixed (rational_pointGroup w a B hB.basis) hy
      (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hB.basis hz))

theorem exists_commutant_projector (hB : Polarized w a Q B) :
    Nonempty (Projector (form (form Q)) H) := by
  have hr (σ : ℂ ≃+* ℂ) (x : Vec J) (hx : x ∈ H) : σ ∘ x ∈ H := by
    induction hx using Submodule.span_induction with
    | zero => simpa only [show σ ∘ (0 : Vec J) = 0 from funext fun _ => σ.map_zero] using (H).zero_mem
    | smul c x _ he =>
      rw [show σ ∘ (c • x) = σ c • (σ ∘ x) from funext fun _ => σ.map_mul _ _]
      exact (H).smul_mem _ he
    | add x y _ _ he hf =>
      rw [show σ ∘ (x+y) = (σ ∘ x) + (σ ∘ y) from funext fun _ => σ.map_add _ _]
      exact (H).add_mem he hf
    | mem x hx =>
      obtain ⟨Y, hy, rfl⟩ := hx
      have hi : Tensor.IntegralVec (pack Y) := fun i => hy.1 _ _
      have he : σ ∘ pack Y = pack Y := by
        funext i
        obtain ⟨d, hd⟩ := hi i
        simp only [Function.comp_apply, ←hd, map_intCast]
      rw [he]
      exact Submodule.subset_span ⟨Y, hy, rfl⟩
  obtain ⟨P, _⟩ := exists_projector (polarized (polarized hB)) H hr (fun z hz x hx => by
    rw [span_fixed hB hz hx]
    exact hx)
  exact ⟨P⟩

private theorem integral_mem {x : Vec J} (hx : x ∈ H) (hi : Tensor.IntegralVec x) :
    unpack x ∈ integralCommutant G := by
  refine ⟨fun i j => hi _, fun T ht => ?_⟩
  have h : H ≤ (Submodule.span ℂ (integralCommutant G)).comap (unpackEquiv E).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Y, hy, rfl⟩
    change unpack (pack Y) ∈ Submodule.span ℂ (integralCommutant G)
    rw [unpack_pack]
    exact Submodule.subset_span hy
  exact (Arithmetic.commutes_on_span (action T) (s:=integralCommutant G) (fun _ hy => (hy.2 T ht).symm)
    (h hx)).symm

private theorem clear_nat (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ R : Matrix (Fin r) (Fin r) ℤ,
      R.map (Int.castRingHom ℂ) = (q:ℂ) • Q.map (algebraMap ℚ ℂ) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun z : Fin r × Fin r => Q z.1 z.2)
  choose v hv using hd
  refine ⟨(d:ℤ).natAbs^2, one_le_pow₀ (Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero d.property)),
    fun i j => (d:ℤ)*v (i, j), ?_⟩
  ext i j
  have h : (v (i, j):ℚ) = (d:ℤ)*Q i j := by simpa [zsmul_eq_mul] using hv (i, j)
  have he : (v (i, j):ℂ) = ((d:ℤ):ℂ)*(Q i j:ℂ) := by exact_mod_cast h
  change (((d:ℤ)*v (i, j):ℤ):ℂ) = (((d:ℤ).natAbs^2:ℕ):ℂ)*(Q i j:ℂ)
  rw [Nat.cast_pow, ←Int.cast_natCast, Int.natCast_natAbs, ←Int.cast_pow, sq_abs, Int.cast_pow,
    Int.cast_mul, he, pow_two, mul_assoc]

/-- Only the polarization enters the bound on a spanning family.
It is enough to clear the projector onto the packed commutant. -/
theorem spans_of_projector (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, ∀ {w a B} (_hB : Polarized w a Q B)
      (K : Projector (form (form Q)) (Submodule.span ℂ (pack '' integralCommutant (pointGroup w a B))))
      (b : ℤ), b ≠ 0 → FixedSpan.Integral ((b:ℂ) • K.val) →
        SpansAt Q (pointGroup w a B) (C*b.natAbs^(2*J)) := by
  let S := (form (form Q)).map (algebraMap ℚ ℂ)
  by_cases hS : S.det = 0
  · exact ⟨0, fun {_ _ _} hB => ((polarized (polarized hB)).form_unit.ne_zero hS).elim⟩
  obtain ⟨q, hq, R, hR⟩ := clear_nat (form (form Q))
  obtain ⟨C, hC⟩ := ShortBasis.spanning S hS q hq R hR
  refine ⟨C+1, ?_⟩
  intro w a B hB K b hb hi
  let W := Submodule.span ℂ (pack '' integralCommutant (pointGroup w a B))
  have hp := polarized (polarized hB)
  obtain ⟨U, hu, he, _, _⟩ := frame hp
  have hm (x) (hx : x ∈ W) : S.mulVec x = (Uᴴ*U).mulVec x := by
    rw [he, symmetric hp, ←mulVec_mulVec, span_fixed hB Complex.I_ne_zero hx]
  choose L hL using hi
  have hx := hC W U hu.ne_zero hm K.val (self_adjoint K) K.lands K.fixes b hb L (Matrix.ext hL)
  let N := (C+1)*b.natAbs^(2*J)
  let F := {x : Vec J | unpack x ∈ integralCommutant (pointGroup w a B) ∧
    (pairing (form (form Q)) x x).re ≤ (N:ℝ)^2}
  have hf : W ≤ Submodule.span ℂ F := by
    refine hx.trans (Submodule.span_mono ?_)
    rintro x ⟨z, hz, hx, hh⟩
    have hi' : Tensor.IntegralVec x := fun i => ⟨z i, congrFun hz i⟩
    rw [hi'.real, Fintype.card_fin] at hh
    refine ⟨integral_mem hx hi', ?_⟩
    rw [pairing_eq_dotProduct, ←Nat.cast_pow]
    refine hh.trans (Nat.cast_le.mpr ?_)
    rw [show N = (C+1)*b.natAbs^(2*J) from rfl, mul_pow, ←pow_mul, show 2*J*2 = 4*J by ring]
    exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (le_self_pow₀ (by omega) (by decide)))
  obtain ⟨v, hv, hv', _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ F
  refine ⟨_, ?_, fun i => unpack (v i), fun i => (hv i).1, fun i => ?_, ?_⟩
  · simpa using (Submodule.span ℂ F).finrank_le
  · simpa only [pack_unpack] using (hv i).2
  intro Y hy
  change Y ∈ Submodule.span ℂ (range ((unpackEquiv E).toLinearMap ∘ v))
  rw [range_comp, ←Submodule.map_span, hv']
  exact ⟨pack Y, hf (Submodule.subset_span ⟨Y, hy, rfl⟩), unpack_pack Y⟩

/-- Integrality is essential here. It lets the centralizer of an
individual endomorphism contain the rational point group once it
contains the Hodge torus. -/
private theorem commutant_of_lie (hB : Polarized w a Q B) {Y : Mat E}
    (hi : FixedSpan.Integral Y)
    (h : ∀ X ∈ lieSpace (rational_pointGroup w a B hB.basis),
      EndHodge.ad X * Y = Y * EndHodge.ad X) : Y ∈ integralCommutant G := by
  have he := action_det_ne hB.basis
  have hg : grade 0 (label a) (action B) ∈ lieSpace (rational_pointGroup 0 (label a) (action B) he) :=
    grade_mem_lie _ _ _ he
  rw [←map_lieSpace w a hB.basis] at hg
  obtain ⟨X, hx, hx'⟩ := hg
  change fderiv ℂ action 1 X = _ at hx'
  rw [fderiv_action_apply] at hx'
  have hy : Y ∈ parabolicSpace (label a) (action B) :=
    parabolic_of_commute_grade he Y (hx' ▸ (h X hx).symm)
  have hr (σ : ℂ ≃+* ℂ) : Y.map σ = Y := by
    ext i j
    obtain ⟨d, hd⟩ := hi i j
    simp only [Matrix.map_apply, ←hd, map_intCast]
  let L := Submodule.span ℂ {Y}
  have hl : RationalSpace L := by
    intro σ T ht
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp ht
    have hh : (z • Y).map σ = σ z • Y.map σ := Matrix.ext fun _ _ => σ.map_mul _ _
    rw [hh, hr]
    exact L.smul_mem _ (Submodule.subset_span (mem_singleton Y))
  have hs : L ≤ parabolicSpace (label a) (action B) :=
    Submodule.span_le.mpr (singleton_subset_iff.mpr hy)
  have ht := commutes_point he hr (fun t _ =>
    (hl.commute_torus (polarized hB) hs (Submodule.subset_span (mem_singleton Y)) t).symm)
  rw [←image_pointGroup w a hB.basis] at ht
  exact ⟨hi, fun T hT => (ht _ ⟨T, hT, rfl⟩).symm.eq⟩

/-- Test on the fourth-order tensors using all columns of a multiple
of the Lie projector. -/
private def equations (A : Mat E) : Matrix (Fin E × Fin J) (Fin J) ℂ :=
  fun t j => EndHodge.ad (EndHodge.ad (unpack (A.col t.1))) t.2 j

private theorem equations_apply (A : Mat E) (v : Vec J) (s : Fin E) (i : Fin J) :
    (equations A).mulVec v (s, i) = (test (unpack v) * A) i s := by
  change (EndHodge.ad (EndHodge.ad (unpack (A.col s)))).mulVec v i =
    (test (unpack v)).mulVec (A.col s) i
  rw [apply_test, ←ad_mulVec_pack, pack_unpack]

private theorem equations_change (A A' : Mat E) (T : Mat r) (ht : IsUnit T.det)
    (ha : A' * action T = action T * A) :
    equations A' * action (action T) = ((action T)⁻¹.transpose ⊗ₖ action (action T)) * equations A := by
  have hu : IsUnit (action T).det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [←mulVec_mulVec, ←mulVec_mulVec]
  have hm := change_test T ht (unpack v)
  rw [pack_unpack] at hm
  have he : test (unpack ((action (action T)).mulVec v)) * A' =
      action (action T) * (test (unpack v) * A) * (action T)⁻¹ := by
    rw [←Matrix.mul_assoc, ←hm, Matrix.mul_assoc _ (action T), ←ha,
      ←Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hu]
  funext ⟨s, i⟩
  rw [equations_apply, he]
  change _ = ∑ t : Fin E × Fin J, (action T)⁻¹ t.1 s * action (action T) i t.2 * (equations A).mulVec v t
  rw [Fintype.sum_prod_type]
  simp only [equations_apply]
  change (∑ t, (∑ j, action (action T) i j * (test (unpack v) * A) j t) * (action T)⁻¹ t s) = _
  simp only [Finset.mul_sum, mul_comm, mul_assoc]

private theorem equations_bound (r : ℕ) :
    ∃ C : ℕ, ∀ (A : Mat (r*r)) (d : ℕ), (∀ i j, ‖A i j‖ ≤ d) → ∀ i j, ‖equations A i j‖ ≤ (C*d:ℕ) := by
  obtain ⟨C, hC⟩ := test_bound r
  refine ⟨r*r*C, fun A d ha ⟨s, i⟩ j => ?_⟩
  let v : Vec ((r*r)*(r*r)) := Pi.single j 1
  have hv (k) : ‖pack (unpack v) k‖ ≤ (1:ℕ) := by
    simp only [pack_unpack, v, Pi.single_apply, Nat.cast_one]
    split <;> simp
  have ht := hC (unpack v) 1 hv
  simp only [mul_one] at ht
  have he := equations_apply A v s i
  rw [show v = Pi.single j 1 from rfl, mulVec_single_one] at he
  change equations A (s, i) j = (test (unpack v) * A) i s at he
  rw [he, Matrix.mul_apply]
  calc
    _ ≤ ∑ _ : Fin (r*r), (C:ℝ)*d := norm_sum_le_of_le _ fun t _ => by
      rw [norm_mul]
      exact mul_le_mul (ht i t) (ha t s) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

private theorem integral_equations {A : Mat E} (ha : FixedSpan.Integral A) :
    FixedSpan.Integral (equations A) := fun i j =>
  integral_ad (integral_ad (show FixedSpan.Integral (unpack (A.col i.1)) from fun _ _ => ha _ _)) i.2 j

private theorem kernel (hB : Polarized w a Q B)
    (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))))
    {d : ℂ} (hd : d ≠ 0) (hi : FixedSpan.Integral (d • P.val)) :
    H = (equations (d • P.val)).mulVecLin.ker := by
  apply integral_kernel_span (integral_equations hi)
  intro x
  have ht : (equations (d • P.val)).mulVec x = 0 ↔ test (unpack x) * P.val = 0 := by
    have he : (equations (d • P.val)).mulVec x = 0 ↔ test (unpack x) * (d • P.val) = 0 := by
      constructor
      · intro h
        ext i s
        rw [←equations_apply, h]
        rfl
      · intro h
        funext ⟨s, i⟩
        rw [equations_apply, h]
        rfl
    rw [he, Matrix.mul_smul, smul_eq_zero, or_iff_right hd]
  rw [ht]
  constructor
  · rintro ⟨Y, hy, rfl⟩
    refine ⟨fun i => hy.1 _ _, Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
    have hh := lie_le (rational_pointGroup w a B hB.basis) (P.lands v) Y hy
    change EndHodge.ad (unpack (P.val.mulVec v)) * Y = Y * EndHodge.ad (unpack (P.val.mulVec v)) at hh
    rw [←mulVec_mulVec, unpack_pack, apply_test, hh, sub_self, zero_mulVec]
    exact (unpackEquiv E).symm.map_zero
  rintro ⟨hx, he⟩
  refine ⟨unpack x, commutant_of_lie hB (fun _ _ => hx _) ?_, pack_unpack x⟩
  intro X hX
  have hm : pack X ∈ subspace (lieSpace (rational_pointGroup w a B hB.basis)) := by
    rwa [mem_subspace, unpack_pack]
  have h : (test (unpack x) * P.val).mulVec (pack X) = 0 := by rw [he, zero_mulVec]
  rw [←mulVec_mulVec, P.fixes _ hm, apply_test, unpack_pack] at h
  exact sub_eq_zero.mp ((unpackEquiv E).symm.map_eq_zero_iff.mp h)

/-- The commutator test intertwines the Weil action. In orthonormal
coordinates its entries are bounded in terms of the integer clearing
the Lie projector, independently of the frame. -/
theorem commutant_denominator (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, ∀ {w a B} (hB : Polarized w a Q B)
      (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))))
      (K : Projector (form (form Q)) (Submodule.span ℂ (pack '' integralCommutant (pointGroup w a B))))
      (d : ℤ), d ≠ 0 → FixedSpan.Integral ((d:ℂ) • P.val) →
      ∃ b : ℤ, b ≠ 0 ∧ b.natAbs ≤ C*d.natAbs^(3*J) ∧ FixedSpan.Integral ((b:ℂ) • K.val) := by
  by_cases hq : Q.det = 0
  · exact ⟨0, fun {_ _ _} hB => (hB.nondegenerate hq).elim⟩
  let I := Fin E × Fin J
  let S' := (form Q).map (algebraMap ℚ ℂ)
  let S := (form (form Q)).map (algebraMap ℚ ℂ)
  let R := S'⁻¹.transpose ⊗ₖ S
  obtain ⟨u, hu, hu'⟩ := FixedSpan.clear (v := S⁻¹) (by
    unfold S
    rw [←EndHodge.map_inv _ (form_det_ne (form_det_ne hq))]
    exact fun i j => ⟨_, rfl⟩)
  obtain ⟨v, hv, hv'⟩ := FixedSpan.clear (v := R) (by
    unfold R S'
    rw [←EndHodge.map_inv _ (form_det_ne hq)]
    exact fun ⟨s, i⟩ ⟨t, j⟩ => ⟨(form Q)⁻¹ t s * form (form Q) i j, Rat.cast_mul _ _⟩)
  obtain ⟨C, hC⟩ := test_denominator (I:=I) (Fin J)
  obtain ⟨M, hM⟩ := equations_bound r
  obtain ⟨L, hL⟩ := exists_nat_ge ‖u*v‖
  let N := max M L
  refine ⟨C*(1+Fintype.card I*N^3)^J, ?_⟩
  intro w a B hB P K d hd hi
  have hd' : (d:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hd'' : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
  obtain ⟨T, ht, _, _, he⟩ := frame hB
  let W₀ := torusOperator w a B Complex.I
  let D' := action W₀
  let U' := action T
  let D := action D'
  let U := action U'
  have hw : IsUnit W₀.det := isUnit_iff_ne_zero.mpr (torus_invertible w a B hB.basis
    (torusOperator_mem w a B hB.basis Complex.I_ne_zero))
  have hD' : IsUnit D'.det := isUnit_iff_ne_zero.mpr (action_det_ne hw.ne_zero)
  have hU' : IsUnit U'.det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  have hU : IsUnit U.det := isUnit_iff_ne_zero.mpr (action_det_ne hU'.ne_zero)
  have h₁ : Uᴴ*U = Dᴴ*S := by
    unfold U D
    rw [show S = action S' from form_map (form_det_ne hq), ←action_star hU', ←action_star hD',
      ←action_mul, ←action_mul]
    exact congrArg action he
  let V := U'⁻¹.transpose ⊗ₖ U
  let E₀ := D'⁻¹.transpose ⊗ₖ D
  have hV : IsUnit V.det := kronecker_unit _ _ (dual_unit _ hU') hU
  have h₂ : Vᴴ*V = E₀ᴴ*R := by
    simp only [V, E₀, R, conjTranspose_kronecker, ←mul_kronecker_mul, h₁, dual_metric S' D' U' he]
  obtain ⟨hpd, hpu⟩ := lie_normal hB P ht he
  let A := (d:ℂ) • P.val
  let A' := (d:ℂ) • (U'*P.val*U'⁻¹)
  have hA : A*D' = D'*A := by
    simp only [A, Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg ((d:ℂ) • ·) hpd
  have hA' : A'*U' = U'*A := by
    simp only [A, A', Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul_cancel_right _ _ hU']
  have hk := kernel hB P hd' hi
  have hf : equations A * K.val = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [←mulVec_mulVec, zero_mulVec]
    exact hk.le (K.lands x)
  have hc : ‖u*v‖ ≤ (N*d.natAbs:ℕ) := hL.trans (Nat.cast_le.mpr
    ((le_max_right M L).trans (le_mul_of_one_le_right' hd'')))
  have hb (i j) : ‖A' i j‖ ≤ d.natAbs := by
    rw [show A' = (d:ℂ) • (U'*P.val*U'⁻¹) from rfl, Matrix.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_intCast, ←Int.cast_abs, ←Nat.cast_natAbs]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hpu i j)
  have hh (i j) : ‖equations A' i j‖ ≤ (N*d.natAbs:ℕ) :=
    (hM A' d.natAbs hb i j).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (le_max_left _ _)))
  obtain ⟨b, hb₀, hb₁, hb₂⟩ := hC S D U K.val R E₀ V (equations A) (equations A')
    (polarized (polarized hB)).form_unit hU hV h₁ h₂ (equations_change A A W₀ hw hA)
    (equations_change A A' T ht hA') (self_adjoint K) hf (fun x hx => K.fixes x (hk.ge hx))
    u v hu hv hu' hv' (integral_equations hi) _ hc hh
  refine ⟨b, hb₀, hb₁.trans ?_, hb₂⟩
  rw [Fintype.card_fin, mul_assoc C, pow_mul d.natAbs 3, ←mul_pow]
  apply Nat.mul_le_mul_left
  refine Nat.pow_le_pow_left ?_ _
  calc
    _ ≤ d.natAbs^3 + Fintype.card I * (N*d.natAbs)^3 :=
      Nat.add_le_add_right (one_le_pow₀ hd'') _
    _ = _ := by ring

/-- Clearing the full point Lie projector suffices to bound the
fourth-order tensors at every polarized frame. -/
theorem spans_of_denominator (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C e : ℕ, ∀ {w a B} (hB : Polarized w a Q B)
      (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis))))
      (d : ℤ), d ≠ 0 → FixedSpan.Integral ((d:ℂ) • P.val) →
        SpansAt Q (pointGroup w a B) (C*d.natAbs^e) := by
  obtain ⟨C, hC⟩ := spans_of_projector Q
  obtain ⟨A, hA⟩ := commutant_denominator Q
  refine ⟨C*A^(2*J), 3*J*(2*J), fun {_ _ _} hB P d hd hi => ?_⟩
  obtain ⟨K⟩ := exists_commutant_projector hB
  obtain ⟨b, hb, hba, hbk⟩ := hA hB P K d hd hi
  refine (hC hB K b hb hbk).mono ?_
  rw [mul_assoc C, pow_mul d.natAbs (3*J), ←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _)

end
end ZilberPink.Coordinates.HodgeCommutant

/-!
## The discriminant of the integral Hodge endomorphisms of End(V)

Use the ordinary trace on End(V), without any choice of polarization.
The determinant is taken in absolute value. Every ℤ-basis of the full order
computes the same number, including the empty basis in rank zero.
-/

namespace ZilberPink.Coordinates.HodgeCommutant
open Matrix EndHodge GradingProjector Set
noncomputable section
variable {r n : ℕ} {G G' : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

private def determinants (G : Set (Mat r)) : Set ℕ :=
  {d | ∃ (n : ℕ) (Y : Fin n → Mat (r*r)), (∀ i, Y i ∈ integralCommutant G) ∧
    LinearIndependent ℂ Y ∧ integralCommutant G ⊆ Submodule.span ℂ (range Y) ∧ (d:ℝ) = ‖(gram Y).det‖}

/-- Absolute discriminant for the ordinary trace on the given representation. -/
def discriminant (G : Set (Mat r)) : ℕ := sInf (determinants G)

private theorem norm_int (b : ℤ) : ‖(b:ℂ)‖ = (b.natAbs:ℝ) := by
  rw [Complex.norm_intCast, ←Int.cast_abs, ←Nat.cast_natAbs]

private theorem discriminant_spec (G : Set (Mat r)) : discriminant G ∈ determinants G := by
  obtain ⟨n, _, Y, hy, hi, _, hs⟩ := integral_basis G
  obtain ⟨b, hb⟩ := gram_integral (fun i => (hy i).1)
  exact Nat.sInf_mem ⟨b.natAbs, n, Y, hy, hi, hs, by rw [←hb, norm_int]⟩

theorem discriminant_le (Y : Fin n → Mat (r*r)) (hy : ∀ i, Y i ∈ integralCommutant G)
    (hi : LinearIndependent ℂ Y) (hs : integralCommutant G ⊆ Submodule.span ℂ (range Y)) :
    (discriminant G : ℝ) ≤ ‖(gram Y).det‖ := by
  obtain ⟨b, hb⟩ := gram_integral (fun i => (hy i).1)
  rw [←hb, norm_int, Nat.cast_le]
  exact Nat.sInf_le ⟨n, Y, hy, hi, hs, by rw [←hb, norm_int]⟩

theorem discriminant_eq (Y : Fin n → Mat (r*r)) (hy : ∀ i, Y i ∈ integralCommutant G)
    (hi : LinearIndependent ℂ Y) (hs : integralCommutant G ⊆ Submodule.span ℤ (range Y))
    (ht : integralCommutant G ⊆ Submodule.span ℂ (range Y)) :
    (discriminant G : ℝ) = ‖(gram Y).det‖ := by
  refine le_antisymm (discriminant_le Y hy hi ht) ?_
  obtain ⟨_, Z, hz, hj, hu, he⟩ := discriminant_spec G
  rw [he]
  exact gram_minimal hi hj (fun i => hs (hz i)) (fun i => hu (hy i))

open private commutant_map from ZilberPink.HodgeHeight.Commutant

private theorem discriminant_transport_le (e : RationalChange r) (hi : e.integral)
    (he : e.act '' G = G') : discriminant G' ≤ discriminant G := by
  obtain ⟨n, Y, hY, hind, hs, hn⟩ := discriminant_spec G
  let u := e.endChange
  let f := sandwich u.l u.v
  have hj : Function.Injective f := Function.LeftInverse.injective u.reverse_act
  have hrev : G ⊆ e.reverse.act '' G' := fun x hx => ⟨_, he.le ⟨x, hx, rfl⟩, e.reverse_act x⟩
  have hS : integralCommutant G' ⊆ Submodule.span ℂ (range (f ∘ Y)) := by
    rw [range_comp, ←Submodule.map_span]
    intro Z hZ
    exact ⟨_, hs (commutant_map e.reverse ⟨hi.2, hi.1⟩ hrev hZ), u.act_reverse Z⟩
  have hh : gram (f ∘ Y) = gram Y := by
    ext i j
    change (u.act (Y i) * u.act (Y j)).trace = (Y i * Y j).trace
    rw [←u.act_mul, RationalChange.act, trace_mul_comm (u.l * _) _, ←mul_assoc, u.vl, one_mul]
  have hb := discriminant_le (f ∘ Y) (fun i => commutant_map e hi he.ge (hY i))
    (hind.map' f (LinearMap.ker_eq_bot.mpr hj)) hS
  rwa [hh, ←hn, Nat.cast_le] at hb

/-- Integral changes of marking preserve the discriminant. -/
theorem discriminant_transport (e : RationalChange r) (hi : e.integral)
    (he : e.act '' G = G') : discriminant G' = discriminant G := by
  refine le_antisymm (discriminant_transport_le e hi he)
    (discriminant_transport_le e.reverse ⟨hi.2, hi.1⟩ ?_)
  rw [←he, ←image_comp, show e.reverse.act ∘ e.act = id from funext e.reverse_act, image_id]

theorem spans_of_discriminant (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C e : ℕ, ∀ {w a B}, Polarized w a Q B →
      0 < discriminant (pointGroup w a B) ∧
      SpansAt Q (pointGroup w a B) (C*(discriminant (pointGroup w a B))^e) := by
  obtain ⟨C, hC⟩ := spans_of_projector Q
  refine ⟨C, 2*(r*r*(r*r)), fun {w a B} hB => ?_⟩
  obtain ⟨n, Y, hy, hi, hs, he⟩ := discriminant_spec (pointGroup w a B)
  obtain ⟨P⟩ := exists_commutant_projector hB
  obtain ⟨b, hb⟩ := gram_integral (fun i => (hy i).1)
  obtain ⟨hn, hp⟩ := gram_clears hB Y hy hi hs P
  rw [←hb] at hn hp he
  rw [norm_int, Nat.cast_inj] at he
  rw [he]
  have hn' : b ≠ 0 := by exact_mod_cast hn
  exact ⟨Int.natAbs_pos.mpr hn', hC hB P b hn' hp⟩

theorem SpansAt.discriminant_bound (hB : Polarized w a Q B) {H : ℕ}
    (h : SpansAt Q (pointGroup w a B) H) :
    let n := r*r*(r*r)
    discriminant (pointGroup w a B) ≤ n.factorial*(1+n)^n*(1+H)^(2*n) := by
  obtain ⟨m, Y, hy, hi, hs, ht⟩ := h.small_determinant hB
  exact Nat.cast_le.mp ((discriminant_le Y hy hi hs).trans ht)

end
end ZilberPink.Coordinates.HodgeCommutant

/-!
## Intrinsic Hodge height and an ordinary trace discriminant

For a fixed pure variation both bounds are polynomial, even at
points approaching the boundary. A uniform discriminant bound on
isolated exceptional points is a separate, open problem.
-/

namespace ZilberPink.Coordinates
open Set
open private HodgeCommutant.transport_back from ZilberPink.HodgeHeight.Commutant
noncomputable section
variable {M : ModelObj} {r : ℕ} (V : Variation M.M r)

namespace HodgeCommutant
open Matrix EndHodge GradingProjector RationalAdvance

/-- Every marking of every maximal point obeys the same bound. -/
theorem spans_of_intrinsicHeight :
    ∃ C e : ℕ, ∀ {Z : Subvariety M.X} {x : M.X}, x ∈ (Z : Set M.X) → V.dimPointLie x = V.data.g Z →
      SpansAt (V.Q x) (V.markedGroup x x) (C*(V.intrinsicHeight Z)^e) := by
  letI := M.M.pathConnected_points
  let z : M.X := Classical.choice inferInstance
  obtain ⟨C, m, hC⟩ := spans_of_denominator (V.Q z)
  obtain ⟨D, hD⟩ := lieDenominator_le_intrinsicHeight (B := M) V
  let n := 9*(r*r)
  refine ⟨C*D^m, n*m, fun {Z x} hx hm => ?_⟩
  let γ := PathConnectedSpace.somePath (M.M.point x) (M.M.point z)
  have hB := V.polarized_transportedFrame γ
  have h₀ := V.polarized x x (V.covers x)
  let G := V.markedGroup_rational (V.covers x)
  obtain ⟨P, _⟩ := exists_projector_lie h₀ (GradingLie.rational_lie G) (GradingLie.closed_lie G)
    (grade_mem_lie _ _ _ h₀.basis)
  obtain ⟨d, hd, hi, he⟩ := (least_at_max V hx hm P).1
  obtain ⟨P', hP'⟩ := transport_projector V γ P
  have h := hC hB P' d hd ((hP' d).mp hi)
  have ht := HodgeCommutant.transport_back (M := M) V γ h
  rw [he] at ht
  refine ht.mono ?_
  rw [pow_mul _ n m, mul_assoc, ←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hD Z) m)

end HodgeCommutant

namespace Variation

/-- The trace is taken on the endomorphism space of the original
lattice. It can differ from the trace in the ring's regular representation. -/
def endDiscriminant {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {A : ProjectiveModel X n} (V : Variation A r) (x : X) : ℕ := HodgeCommutant.discriminant (V.markedGroup x x)

theorem endDiscriminant_eq {Z : Subvariety M.X} {x y : M.X}
    (hx : x ∈ (Z : Set M.X)) (hy : y ∈ (Z : Set M.X))
    (hg : V.dimPointLie x = V.data.g Z) (hg' : V.dimPointLie y = V.data.g Z) :
    V.endDiscriminant x = V.endDiscriminant y := by
  obtain ⟨γ, _, he⟩ := (V.label_eq_iff_path_smooth M.smooth le_rfl hx hy hg hg').mp rfl
  exact (HodgeCommutant.discriminant_transport (V.transportChange γ) (V.transportChange_integral γ) he).symm

private theorem compose_bound (A C e n : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    A*(1+C*x^e)^n ≤ (A*(1+C)^n)*x^(e*n) := by
  rw [pow_mul, mul_assoc, ←mul_pow, add_mul, one_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (one_le_pow₀ hx) _) _)

theorem intrinsicHeight_le_discriminant :
    ∃ C e : ℕ, ∀ {Z : Subvariety M.X} {x : M.X}, x ∈ (Z : Set M.X) → V.dimPointLie x = V.data.g Z →
      0 < V.endDiscriminant x ∧ V.intrinsicHeight Z ≤ C*(V.endDiscriminant x)^e := by
  letI := M.M.pathConnected_points
  let z : M.X := Classical.choice inferInstance
  obtain ⟨C, m, hC⟩ := HodgeCommutant.spans_of_discriminant (V.Q z)
  obtain ⟨D, n, hD⟩ := HodgeCommutant.intrinsicHeight_le (M := M) V
  refine ⟨D*(1+C)^n, m*n, fun {Z x} hx hm => ?_⟩
  let γ := PathConnectedSpace.somePath (M.M.point x) (M.M.point z)
  let u := V.transportChange γ
  have hI := V.transportChange_integral γ
  have hB := V.polarized_transportedFrame γ
  have hG := (V.pointGroup_transportedFrame γ).symm
  obtain ⟨hp, hs⟩ := hC hB
  rw [HodgeCommutant.discriminant_transport u hI hG] at hp hs
  have ht := HodgeCommutant.transport_back (M := M) V γ hs
  exact ⟨hp, (hD hx hm ht).trans (compose_bound _ _ _ _ hp)⟩

theorem discriminant_le_intrinsicHeight :
    ∃ C e : ℕ, ∀ {Z : Subvariety M.X} {x : M.X}, x ∈ (Z : Set M.X) → V.dimPointLie x = V.data.g Z →
      V.endDiscriminant x ≤ C*(V.intrinsicHeight Z)^e := by
  obtain ⟨C, e, h⟩ := HodgeCommutant.spans_of_intrinsicHeight (M := M) V
  let n := r*r*(r*r)
  refine ⟨n.factorial*(1+n)^n*(1+C)^(2*n), e*(2*n), fun {Z x} hx hg => ?_⟩
  have hb := (h hx hg).discriminant_bound (V.polarized x x (V.covers x))
  exact hb.trans (compose_bound _ _ _ _ (le_trans (by decide) (V.two_le_intrinsicHeight Z)))

private theorem maximal_at_point (x : M.X) : V.dimPointLie x = V.data.g (point x) := by
  obtain ⟨t, ht, h⟩ := (V.group_isGreatest (point x)).1
  exact (show t = x from ht) ▸ h

/-- On each full-period input, uniformity is needed only at the
maximal point drops. No single constant for different inputs is required. -/
theorem finiteOptima_iff_discriminant : V.FiniteOptima ↔ ∀ Y, V.data.p Y = sdim Y →
    ∃ N : ℕ, ∀ x ∈ V.maximalDropsIn (A := M) Y, V.endDiscriminant x ≤ N := by
  constructor
  · intro h Y _
    obtain ⟨N, hN⟩ := ((V.finite_maximalDropsIn h Y).image V.endDiscriminant).bddAbove
    exact ⟨N, fun x hx => hN ⟨x, hx, rfl⟩⟩
  intro h
  obtain ⟨C, e, hC⟩ := V.intrinsicHeight_le_discriminant (M := M)
  apply V.finiteOptima_iff_relativeHeight.mpr
  intro Y hY
  obtain ⟨N, hN⟩ := h Y hY
  refine ⟨C*N^e, fun x hx => ?_⟩
  exact (hC (show x ∈ (point x : Set M.X) from rfl) (maximal_at_point V x)).2.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hN x hx) _))

end Variation

namespace OrbitLoss
open WeightedVariation PairProjector Classical
variable {B : ModelObj}
local notation "W" => WeightedVariation B.M 0

/-- The losing pair may depend on the point. -/
def PairDiscriminant (H : Finset W) (Y : Subvariety B.X) (T : Set B.X) : Prop :=
  ∃ N : ℕ, ∀ x ∈ T, ∃ U ∈ H, ∃ V ∈ H,
    (U.plus V).V.pointOrbitRank x < (U.plus V).V.data.a Y ∧ (U.plus V).V.endDiscriminant x ≤ N

private theorem PairDiscriminant.of_finite {H : Finset W} {Y : Subvariety B.X} {T : Set B.X}
    (hs : T ⊆ (sum H.toList).V.maximalDropsIn (A := B) Y) (ht : T.Finite) : PairDiscriminant (B := B) H Y T := by
  letI := ht.to_subtype
  let f := fun i : ↥H × ↥H × ↥T => (i.1.val.plus i.2.1.val).V.endDiscriminant i.2.2.val
  obtain ⟨N, hN⟩ := Finite.exists_le f
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨hy, hl, _⟩ := hs hx
  rw [Variation.source_defect_point, Variation.source_defect_sdim] at hl
  have hp : (sum H.toList).V.data.a (point x) < (sum H.toList).V.data.a Y := by
    have hd : 0 ≤ sdim Y := Int.natCast_nonneg _
    rw [Variation.domain_point]
    omega
  obtain ⟨U, hu, V, hv, hr⟩ := (PairDrop.lt_iff (B := B) H.toList (show point x ≤ Y from singleton_subset_iff.mpr hy)).mp hp
  rw [Variation.domain_point] at hr
  rw [Finset.mem_toList] at hu hv
  exact ⟨U, hu, V, hv, hr, hN (⟨U, hu⟩, ⟨V, hv⟩, ⟨x, hx⟩)⟩

private theorem PairDiscriminant.bound {H : Finset W} {Y : Subvariety B.X} {T : Set B.X}
    (h : PairDiscriminant (B := B) H Y T) : Bound (B := B) H.toList Y T := by
  obtain ⟨R, h⟩ := h
  have hb (U V : W) : ∃ K : ℕ, ∀ x, (U.plus V).V.endDiscriminant x ≤ R →
      GradingProjector.Cert (U.plus V).V x K ((U.plus V).V.pointOrbitRank x) := by
    let A := (U.plus V).V
    obtain ⟨C, e, hC⟩ := A.intrinsicHeight_le_discriminant (M := B)
    obtain ⟨D, hD⟩ := RationalAdvance.lieDenominator_le_intrinsicHeight (B := B) A
    refine ⟨D*(C*R^e)^(9*((U.plus V).r*(U.plus V).r)), fun x hx => ?_⟩
    have hx' : x ∈ (point x : Set B.X) := rfl
    have ha := (hC hx' (Variation.maximal_at_point A x)).2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx e))
    have hc := RationalAdvance.cert (B := B) A hx'
    rw [Variation.domain_point] at hc
    exact hc.mono ((hD _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))) le_rfl
  let I := ↥H × ↥H
  choose n hn using fun i : I => hb i.1 i.2
  obtain ⟨N, hN⟩ := Finite.exists_le n
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨U, hu, V, hv, hr, hv'⟩ := h x hx
  let i : ↥H × ↥H := (⟨U, hu⟩, ⟨V, hv⟩)
  have hc : GradingProjector.Cert (U.plus V).V x (n i) ((U.plus V).V.pointOrbitRank x) := hn i x hv'
  exact ⟨U, Finset.mem_toList.mpr hu, V, Finset.mem_toList.mpr hv, hc.mono (hN i) (by omega)⟩

/-- Uniformity on the isolated exceptional points remains open. -/
def IsolatedDiscriminant : Prop := IsolatedFactorTest fun B H Y T => PairDiscriminant (B := B) H Y T

theorem conjecture_iff_isolated_discriminant : BKU.Conjecture ↔ IsolatedDiscriminant := by
  constructor
  · intro h B d z H Y hd he hf ha hr hp
    obtain ⟨hi, hl⟩ := isolated_finiteness h B d z H Y hd he hf ha hr hp
    exact ⟨fun hc => PairDiscriminant.of_finite inter_subset_right (hi hc),
      fun hc => PairDiscriminant.of_finite (fun _ hx => hx.1) (hl hc)⟩
  intro h
  apply conjecture_iff_isolated_estimate.mpr
  intro B d z H Y hd he hf ha hr hp
  obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
  exact ⟨fun hc => (hi hc).bound, fun hc => (hl hc).bound⟩

end OrbitLoss
end
end ZilberPink.Coordinates
