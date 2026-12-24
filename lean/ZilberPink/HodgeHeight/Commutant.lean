import ZilberPink.HodgeHeight.ExactRank
import ZilberPink.BKUCoupledProjection

/-! # Integral Hodge endomorphisms of the endomorphism space -/

/-!
## Clearing the projector from fourth-order tensors

Use the simultaneous commutator test on the endomorphism space.
The equations are integral in the lattice marking and short in an
orthonormal frame. The bound uses only the fixed polarization.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open Matrix EndHodge GradingProjector Intrinsic
open private self_adjoint from ZilberPink.PointBounds.Height
open private action_star from ZilberPink.PointBounds.TensorTests
noncomputable section
variable {r : ℕ}
local notation "E" => r*r
local notation "J" => (r*r)*(r*r)

private def test (Y : Mat E) : Matrix (Fin J) (Fin E) ℂ :=
  LinearMap.toMatrix' ((unpackEquiv E).symm.toLinearMap.comp
    ((LinearMap.mulRight ℂ Y - LinearMap.mulLeft ℂ Y).comp (ad.comp (unpackEquiv r).toLinearMap)))

private theorem apply_test (Y : Mat E) (x : Vec E) :
    (test Y).mulVec x = pack (EndHodge.ad (unpack x)*Y - Y*EndHodge.ad (unpack x)) :=
  LinearMap.toMatrix'_mulVec _ _

private theorem column (Y : Mat E) (i : Fin E) :
    (test Y).col i = (EndHodge.ad (EndHodge.ad (unpack (Pi.single i 1)))).mulVec (pack Y) := by
  rw [ad_mulVec_pack, ←apply_test, mulVec_single_one]

private theorem integral_ad {A : Mat r} (h : FixedSpan.Integral A) : FixedSpan.Integral (EndHodge.ad A) := by
  choose X he using h
  let T : Matrix (Fin r) (Fin r) ℤ := X
  let f := Int.castRingHom ℂ
  have ht : T.map f = A := Matrix.ext he
  have hs : (pair T 1 - pair 1 T).map f = EndHodge.ad A := by
    rw [Matrix.map_sub _ f.map_sub, pair_map, pair_map, ht, Matrix.map_one _ f.map_zero f.map_one]
    rfl
  rw [←hs]
  exact fun i j => ⟨_, rfl⟩

private theorem integral_test {Y : Mat E} (h : FixedSpan.Integral Y) : FixedSpan.Integral (test Y) := by
  intro i j
  have hy : Tensor.IntegralVec (pack Y) := fun t => h _ _
  have hx : FixedSpan.Integral (unpack (Pi.single j (1:ℂ))) := by
    intro a b
    simp only [unpack, Pi.single_apply]
    split
    · exact ⟨1, Int.cast_one⟩
    · exact ⟨0, Int.cast_zero⟩
  have hp := hy.mulVec (integral_ad (integral_ad hx))
  rw [←column] at hp
  exact hp i

private theorem change_test (T : Mat r) (ht : IsUnit T.det) (Y : Mat E) :
    test (unpack ((action (action T)).mulVec (pack Y))) * action T =
      action (action T) * test Y := by
  let U := action T
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  have he (X : Mat r) : EndHodge.ad (T*X*T⁻¹) = U * EndHodge.ad X * U⁻¹ := by
    unfold U
    rw [←action_inv ht.ne_zero]
    simp only [action, EndHodge.ad, Matrix.nonsing_inv_nonsing_inv T ht, mul_sub, sub_mul,
      EndHodge.pair_mul, one_mul, mul_one, T.mul_nonsing_inv ht, mul_assoc]
  refine Matrix.ext_iff_mulVec.mpr fun x => (unpackEquiv E).injective ?_
  simp only [←mulVec_mulVec, apply_test, show ∀ v, unpackEquiv E v = unpack v from fun _ => rfl,
    unpack_pack, show action (action T) = pair U U⁻¹ from rfl, unpack_mulVec]
  rw [show action T = pair T T⁻¹ from rfl, unpack_mulVec, he]
  simp only [mul_sub, sub_mul, mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]

variable (r) in
private theorem test_bound :
    ∃ C : ℕ, ∀ (Y : Mat E) (H : ℕ), (∀ i, ‖pack Y i‖ ≤ H) → ∀ i j, ‖test Y i j‖ ≤ (C*H:ℕ) := by
  let f := fun j : Fin E =>
    (EndHodge.ad (EndHodge.ad (unpack (Pi.single j 1)))).mulVecLin.toContinuousLinearMap
  obtain ⟨c, hc⟩ := Finite.exists_le (fun j => ‖f j‖)
  obtain ⟨C, hC⟩ := exists_nat_ge c
  refine ⟨C, fun Y H h i j => ?_⟩
  change ‖(test Y).col j i‖ ≤ _
  rw [column, Nat.cast_mul]
  exact ((norm_le_pi_norm (f j (pack Y)) i).trans ((f j).le_opNorm _)).trans
    (mul_le_mul ((hc j).trans hC) ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr h)
      (norm_nonneg _) (Nat.cast_nonneg _))

private theorem frame_bound (Q : Matrix (Fin r) (Fin r) ℚ) (D U : Mat r)
    (he : Uᴴ * U = Dᴴ * Q.map (algebraMap ℚ ℂ)) {x : Vec r} (hx : Tensor.IntegralVec x)
    (hd : D.mulVec x = x) {H : ℕ} (hh : (pairing Q x x).re ≤ (H:ℝ)^2) :
    ∀ i, ‖U.mulVec x i‖ ≤ H := by
  have h : ∑ i, ‖U.mulVec x i‖^2 = (pairing Q x x).re := by
    rw [←gram_size, he, ←mulVec_mulVec, dotProduct_mulVec, ←star_mulVec, hd, hx.real, pairing_eq_dotProduct]
  intro i
  exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
    ((Finset.single_le_sum (f:=fun j => ‖U.mulVec x j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (h.le.trans hh))

/-- A short family need only cut out the subspace by commutators.
The members need only be fixed by the Weil operator. -/
theorem fourth_denominator (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, ∀ {w a B} (_hB : Polarized w a Q B) {n H : ℕ} (_hn : n ≤ J) (Y : Fin n → Mat E),
      (∀ i, FixedSpan.Integral (Y i)) →
      (∀ i, (action (action (torusOperator w a B Complex.I))).mulVec (pack (Y i)) = pack (Y i)) →
      (∀ i, (pairing (form (form Q)) (pack (Y i)) (pack (Y i))).re ≤ (H:ℝ)^2) →
      ∀ (L : Submodule ℂ (Mat r)), (∀ X, X ∈ L ↔ ∀ i, EndHodge.ad X * Y i = Y i * EndHodge.ad X) →
      ∀ P : Projector (form Q) (subspace L),
        ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ C * (1+H)^(3*(r*r)) := by
  by_cases hq : Q.det = 0
  · exact ⟨0, fun {_ _ _} hB => (hB.nondegenerate hq).elim⟩
  let S := (form Q).map (algebraMap ℚ ℂ)
  let R := (form (form Q)).map (algebraMap ℚ ℂ)
  obtain ⟨b, hb, hS⟩ := FixedSpan.clear (v := S⁻¹) (by
    unfold S
    rw [←EndHodge.map_inv _ (form_det_ne hq)]
    exact fun i j => ⟨_, rfl⟩)
  obtain ⟨c, hc, hR⟩ := FixedSpan.clear (v := R) (fun i j => ⟨_, rfl⟩)
  obtain ⟨C, hC⟩ := polarized_denominator E
  obtain ⟨M, hM⟩ := test_bound r
  obtain ⟨N, hN⟩ := exists_nat_ge ‖b*c‖
  let K := max M N
  refine ⟨C*(1+J*J*K^3)^E, ?_⟩
  intro w a B hB n H hn Y hi hw hh L hl P
  obtain ⟨T, ht, _, _, he⟩ := frame hB
  let W := torusOperator w a B Complex.I
  let D := action W
  let U := action T
  have hW : IsUnit W.det := isUnit_iff_ne_zero.mpr (torus_invertible w a B hB.basis
    (torusOperator_mem w a B hB.basis Complex.I_ne_zero))
  have hd : IsUnit D.det := isUnit_iff_ne_zero.mpr (action_det_ne hW.ne_zero)
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr (action_det_ne ht.ne_zero)
  have hu' : IsUnit (action U).det := isUnit_iff_ne_zero.mpr (action_det_ne hu.ne_zero)
  have hm : (action U)ᴴ * action U = (action D)ᴴ * R := by
    rw [show R = action S from form_map (form_det_ne hq), ←action_star hu, ←action_star hd, ←action_mul, ←action_mul]
    exact congrArg action he
  let F := fun i => test (Y i)
  let G := fun i => test (unpack ((action U).mulVec (pack (Y i))))
  have hf (i) : F i * D = action D * F i := by
    have h := change_test W hW (Y i)
    rwa [hw, unpack_pack] at h
  have hg (i) : G i * U = action U * F i := change_test T ht (Y i)
  have hk (x) : x ∈ subspace L ↔ ∀ i, (F i).mulVec x = 0 := by
    rw [mem_subspace, hl]
    refine forall_congr' fun i => ?_
    rw [show F i = test (Y i) from rfl, apply_test, ←sub_eq_zero]
    exact ((unpackEquiv E).symm.map_eq_zero_iff).symm
  have hfp (i) : F i * P.val = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [←mulVec_mulVec, zero_mulVec]
    exact (hk _).mp (P.lands x) i
  obtain ⟨A, hA⟩ := integral_gram hR hS (F:=F) (fun i => integral_test (hi i))
  have hc' : ‖b*c‖ ≤ (K*(1+H):ℕ) := hN.trans (Nat.cast_le.mpr
    ((le_max_right M N).trans (le_mul_of_one_le_right' (by omega))))
  have hG (i j t) : ‖G i j t‖ ≤ (K*(1+H):ℕ) := by
    have h := frame_bound _ _ _ hm (show Tensor.IntegralVec (pack (Y i)) from fun s => hi i _ _) (hw i) (hh i)
    exact (hM _ H (by rwa [pack_unpack]) j t).trans (Nat.cast_le.mpr (Nat.mul_le_mul (le_max_left M N) (by omega)))
  obtain ⟨d, hd', hle, Z, hZ⟩ := hC S D U P.val R (action D) (action U) F G
    (EndHodge.polarized hB).form_unit hu hu' he hm hf hg (self_adjoint P) hfp
    (fun x hx => P.fixes x ((hk x).mpr hx)) (b*c) A (mul_ne_zero hb hc) hA _ hc' hG
  refine ⟨d, hd', fun i j => ⟨Z i j, congrFun (congrFun hZ i) j⟩, hle.trans ?_⟩
  rw [Fintype.card_fin, Fintype.card_fin, mul_assoc C, pow_mul (1+H) 3, ←mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  calc
    _ ≤ (1+H)^3 + J*J*(K*(1+H))^3 := by gcongr; exact one_le_pow₀ (by omega)
    _ = _ := by ring

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## Orbit rank from integral endomorphisms of the adjoint representation

The infinitesimal centralizer contains the point Lie algebra. It also
preserves that algebra because a multiple of its projector is one of
the integral commuting endomorphisms.
-/

namespace ZilberPink.Coordinates.HodgeCommutant

open Matrix EndHodge GradingProjector Set
open private QuadraticLie.ad_bracket from ZilberPink.HodgeHeight.Grading
open private CoupledLie.commutes_point from ZilberPink.BKUCoupledProjection
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} {Q : Matrix (Fin r) (Fin r) ℚ}
    {w : ℤ} {a : Fin r → ℤ} {B : Mat r}

def integralCommutant (G : Set (Mat r)) : Set (Mat (r*r)) :=
  {Y | FixedSpan.Integral Y ∧ ∀ T ∈ G, action T * Y = Y * action T}

def SpansAt (Q : Matrix (Fin r) (Fin r) ℚ) (G : Set (Mat r)) (H : ℕ) : Prop :=
  ∃ n ≤ r*r*(r*r), ∃ Y : Fin n → Mat (r*r), (∀ i, Y i ∈ integralCommutant G) ∧
    (∀ i, (pairing (form (form Q)) (pack (Y i)) (pack (Y i))).re ≤ (H:ℝ)^2) ∧
    integralCommutant G ⊆ Submodule.span ℂ (range Y)

theorem fixed (hG : RationalGroup G) {Y : Mat (r*r)} (hY : Y ∈ integralCommutant G) {T : Mat r} (ht : T ∈ G) :
    (action (action T)).mulVec (pack Y) = pack Y := by
  apply (unpackEquiv (r*r)).injective
  change unpack ((pair (action T) (action T)⁻¹).mulVec (pack Y)) = unpack (pack Y)
  rw [unpack_mulVec, unpack_pack, hY.2 T ht, mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (action_det_ne (hG.det_ne ht))), mul_one]

def space (G : Set (Mat r)) : Submodule ℂ (Mat r) where
  carrier := {X | ∀ Y ∈ integralCommutant G, QuadraticLie.ad X * Y = Y * QuadraticLie.ad X}
  zero_mem' _ _ := by simp
  add_mem' hx hz Y hy := by rw [map_add, add_mul, mul_add, hx Y hy, hz Y hy]
  smul_mem' c _ hx Y hy := by rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, hx Y hy]

theorem lie_le (hG : RationalGroup G) : lieSpace hG ≤ space G := by
  intro X hx Y hy
  exact Arithmetic.commutes_on_span Y (s := action '' G) (fun _ ⟨T, ht, he⟩ => he ▸ hy.2 T ht)
    (QuadraticLie.lie_le hG hx)

theorem closed (G : Set (Mat r)) : GradingLie.Closed (space G) := by
  intro X hx Z hz Y hy
  rw [QuadraticLie.ad_bracket]
  have h : Commute (QuadraticLie.ad X) Y := hx Y hy
  have h' : Commute (QuadraticLie.ad Z) Y := hz Y hy
  exact ((h.mul_left h').sub_left (h'.mul_left h)).eq

theorem rational (G : Set (Mat r)) : RationalSpace (space G) := by
  intro σ X hx Y hy
  have hy' : Y.map σ = Y := by
    ext i j
    obtain ⟨n, hn⟩ := hy.1 i j
    simp [← hn]
  have he : (QuadraticLie.ad X).map σ = QuadraticLie.ad (X.map σ) := by
    change (pair X 1 - pair 1 X).map σ.toRingHom = _
    rw [Matrix.map_sub _ σ.toRingHom.map_sub, pair_map, pair_map,
      Matrix.map_one _ σ.toRingHom.map_zero σ.toRingHom.map_one]
    rfl
  have h := congrArg (fun T : Mat (r*r) => T.map σ) (hx Y hy)
  simpa only [Matrix.map_mul, hy', he] using h

theorem normalizes (hB : Polarized w a Q B) :
    ∀ X ∈ space (pointGroup w a B), ∀ Z ∈ lieSpace (rational_pointGroup w a B hB.basis),
      X*Z-Z*X ∈ lieSpace (rational_pointGroup w a B hB.basis) := by
  let hG := rational_pointGroup w a B hB.basis
  obtain ⟨P, hP⟩ := exists_projector_lie hB (GradingLie.rational_lie hG)
    (GradingLie.closed_lie hG) (grade_mem_lie w a B hB.basis)
  obtain ⟨d, hd, hi⟩ := P.clears
  have ht : (d:ℂ) • P.val ∈ integralCommutant (pointGroup w a B) := by
    refine ⟨hi, fun T hT => ?_⟩
    have ha : action T ∈ pointGroup 0 (label a) (action B) := by
      rw [← image_pointGroup w a hB.basis]
      exact ⟨T, hT, rfl⟩
    have hc := CoupledLie.commutes_point (action_det_ne hB.basis) P.rational hP _ ha
    rw [Matrix.mul_smul, Matrix.smul_mul, hc.eq]
  intro X hx Z hz
  have he : EndHodge.ad X * P.val = P.val * EndHodge.ad X := by
    have h := hx _ ht
    rw [Matrix.mul_smul, Matrix.smul_mul] at h
    exact smul_right_injective _ (Int.cast_ne_zero.mpr hd) h
  have hm : pack Z ∈ subspace (lieSpace hG) := by rwa [mem_subspace, unpack_pack]
  have hh := P.lands ((EndHodge.ad X).mulVec (pack Z))
  rw [mulVec_mulVec, ← he, ← mulVec_mulVec, P.fixes _ hm, ad_mulVec_pack, mem_subspace, unpack_pack] at hh
  exact hh

theorem rank_eq (hB : Polarized w a Q B) :
    Filtered.rank (parabolicSpace a B) (space (pointGroup w a B)) =
      Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) := by
  let hG := rational_pointGroup w a B hB.basis
  exact le_antisymm (GradeProjection.rank_le_of_normalizes hB.basis
    (grade_mem_lie w a B hB.basis) (GradingLie.closed_lie hG) (normalizes hB))
    (Filtered.rank_mono _ (lie_le hG))

/-- The denominator bound uses only a spanning family of commuting integral
endomorphisms in tensor degree four. -/
theorem projector (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C e : ℕ, ∀ {w a B} (hB : Polarized w a Q B) (H : ℕ), SpansAt Q (pointGroup w a B) H →
      ∃ (L : Submodule ℂ (Mat r)) (P : Projector (form Q) (subspace L)),
        RationalSpace L ∧ GradingLie.Closed L ∧ grade w a B ∈ L ∧
        Filtered.rank (parabolicSpace a B) L ≤
          Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) ∧
        ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ C*(1+H)^e ∧ FixedSpan.Integral ((d:ℂ) • P.val) := by
  obtain ⟨C, hC⟩ := QuadraticLie.fourth_denominator Q
  refine ⟨C, 3*(r*r), ?_⟩
  rintro w a B hB H ⟨n, hn, Y, hY, hsize, hspan⟩
  let G := pointGroup w a B
  let hG := rational_pointGroup w a B hB.basis
  have hg := lie_le hG (grade_mem_lie w a B hB.basis)
  obtain ⟨P, _⟩ := exists_projector_lie hB (rational G) (closed G) hg
  refine ⟨space G, P, rational G, closed G, hg, (rank_eq hB).le, ?_⟩
  have hw := torus_le_pointGroup w a B (torusOperator_mem w a B hB.basis Complex.I_ne_zero)
  have hl (X : Mat r) : X ∈ space G ↔ ∀ i, EndHodge.ad X * Y i = Y i * EndHodge.ad X := by
    refine ⟨fun h i => h _ (hY i), fun h U hU => ?_⟩
    exact (Arithmetic.commutes_on_span (EndHodge.ad X) (s := range Y)
      (by rintro _ ⟨i, rfl⟩; exact (h i).symm) (hspan hU)).symm
  obtain ⟨d, hd, hi, hb⟩ := hC hB hn Y (fun i => (hY i).1)
    (fun i => fixed hG (hY i) hw) hsize (space G) hl P
  exact ⟨d, hd, hb, hi⟩

end
end ZilberPink.Coordinates.HodgeCommutant

namespace ZilberPink.Coordinates.HodgeCommutant

open Matrix EndHodge
open private CoupledLie.commutes_point from ZilberPink.BKUCoupledProjection

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

/-- In the given lattice these are exactly the integral classes of type
(0, 0) in End(End(V)) at the chosen fiber. -/
theorem mem_commutant_iff_hodge (hB : Polarized w a Q B) (Y : Mat (r*r)) :
    Y ∈ integralCommutant (pointGroup w a B) ↔
      FixedSpan.Integral Y ∧ pack Y ∈ piece (label (label a)) (action (action B)) 0 := by
  have hb := action_det_ne hB.basis
  rw [weightZero_piece_iff (action_det_ne hb)]
  simp only [zpow_zero, one_smul]
  constructor
  · intro h
    refine ⟨h.1, fun z hz => ?_⟩
    rw [← action_torusOperator 0 _ hb hz, ← action_torusOperator _ _ hB.basis hz]
    exact fixed (rational_pointGroup w a B hB.basis) h
      (torus_le_pointGroup w a B (torusOperator_mem w a B hB.basis hz))
  rintro ⟨hi, h⟩
  have hr (σ : ℂ ≃+* ℂ) : Y.map σ = Y := by
    ext i j
    obtain ⟨n, hn⟩ := hi i j
    simp [← hn]
  have ht (z : ℂ) (hz : z ≠ 0) : Commute Y (torusOperator 0 (label a) (action B) z) := by
    let A := torusOperator 0 (label a) (action B) z
    have hA : A.det ≠ 0 := torus_invertible _ _ _ hb (torusOperator_mem _ _ _ hb hz)
    have he := congrArg unpack (h z hz)
    rw [← action_torusOperator 0 _ hb hz, action, unpack_mulVec, unpack_pack] at he
    change A*Y*A⁻¹ = Y at he
    change Y*A = A*Y
    exact (congrArg (· * A) he.symm).trans (nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hA))
  have hc := CoupledLie.commutes_point hb hr ht
  rw [← image_pointGroup w a hB.basis] at hc
  exact ⟨hi, fun T hT => (hc _ ⟨T, hT, rfl⟩).symm.eq⟩

end ZilberPink.Coordinates.HodgeCommutant

/-!
## Measuring the Hodge tensors using endomorphisms of the endomorphism space

The bound uses polarization lengths. It is unchanged by integral
isometries, even when their entries are arbitrarily large.
-/

namespace ZilberPink.Coordinates.HodgeCommutant
open Matrix EndHodge GradingProjector Set
noncomputable section
variable {r : ℕ} {Q Q' : Matrix (Fin r) (Fin r) ℚ} {G G' : Set (Mat r)}

private theorem commutant_map (e : RationalChange r) (hi : e.integral) (hg : G' ⊆ e.act '' G)
    {Y : Mat (r*r)} (hY : Y ∈ integralCommutant G) : e.endChange.act Y ∈ integralCommutant G' := by
  constructor
  · have h := integral_conjugate (RationalChange.endChange_integral hi)
      (show FixedSpan.Integral ((1:ℂ) • Y) by simpa using hY.1)
    simpa using h
  intro T hT
  obtain ⟨X, hX, rfl⟩ := hg hT
  have he : action (e.act X) = e.endChange.act (action X) := by
    simp only [RationalChange.act, action_mul]
    rfl
  rw [he, ←e.endChange.act_mul, ←e.endChange.act_mul, hY.2 _ hX]

private theorem pack_act (e : RationalChange r) (Y : Mat r) :
    pack (e.act Y) = (action e.l).mulVec (pack Y) := by
  apply (unpackEquiv r).injective
  change unpack (pack (e.act Y)) = unpack ((EndHodge.pair e.l e.l⁻¹).mulVec (pack Y))
  rw [unpack_mulVec, unpack_pack, unpack_pack, Matrix.inv_eq_right_inv e.lv]
  rfl

theorem SpansAt.transport {H : ℕ} (h : SpansAt Q G H) (e : RationalChange r)
    (hi : e.integral) (hq : Q.det ≠ 0) (hq' : Q'.det ≠ 0)
    (hp : ∀ u v, pairing Q' (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v)
    (hg : e.act '' G = G') : SpansAt Q' G' H := by
  obtain ⟨n, hn, Y, hy, hh, hs⟩ := h
  let f := sandwich e.endChange.l e.endChange.v
  have hrev : G ⊆ e.reverse.act '' G' := fun x hx =>
    ⟨_, hg.le ⟨x, hx, rfl⟩, e.reverse_act x⟩
  refine ⟨n, hn, f ∘ Y, fun i => commutant_map e hi hg.ge (hy i), fun i => ?_, ?_⟩
  · change (pairing _ (pack (e.endChange.act (Y i))) (pack (e.endChange.act (Y i)))).re ≤ _
    rw [pack_act]
    exact (congrArg Complex.re (pairing_transport (form_det_ne hq') (form_det_ne hq)
      (pairing_transport hq' hq hp) _ _)).le.trans (hh i)
  intro Z hZ
  have hv := commutant_map e.reverse ⟨hi.2, hi.1⟩ hrev hZ
  rw [range_comp, ←Submodule.map_span]
  exact ⟨_, hs hv, e.endChange.act_reverse Z⟩

theorem SpansAt.mono {N M : ℕ} (h : SpansAt Q G N) (hle : N ≤ M) : SpansAt Q G M := by
  obtain ⟨n, hn, Y, hy, hh, hs⟩ := h
  exact ⟨n, hn, Y, hy, fun i => (hh i).trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hle) _), hs⟩

open RationalAdvance
variable {M : ModelObj} (V : Variation M.M r)

/-- The constants depend on the variation alone. This bounds the
lengths in all prescribed tensor formats using just one format. -/
theorem intrinsicHeight_le :
    ∃ C e : ℕ, ∀ {Z : Subvariety M.X} {x : M.X}, x ∈ (Z : Set M.X) → V.dimPointLie x = V.data.g Z →
      ∀ {N : ℕ}, SpansAt (V.Q x) (V.markedGroup x x) N → V.intrinsicHeight Z ≤ C*(1+N)^e := by
  letI := M.M.pathConnected_points
  let z : M.X := Classical.choice inferInstance
  obtain ⟨C, m, hC⟩ := projector (V.Q z)
  obtain ⟨D, n, hD⟩ := length_of_rank V.weight V.label (V.Q z)
  refine ⟨D*C^n, m*n, fun {Z x} hx hm {N} hN => ?_⟩
  let γ := PathConnectedSpace.somePath (M.M.point x) (M.M.point z)
  let u := V.transportChange γ
  have hI := V.transportChange_integral γ
  have hQ := V.transportChange_isometry γ
  have hB := V.polarized_transportedFrame γ
  have ht := hN.transport u hI (V.polarized x x (V.covers x)).nondegenerate hB.nondegenerate
    hQ (V.pointGroup_transportedFrame γ).symm
  obtain ⟨L, P, hr, hc, hg, hd, d, hd', hn, hi⟩ := hC hB N ht
  have h := hD hB L hr hc hg hd P d hd' hi
  have hZ := V.intrinsicHeight_le Z ((V.intrinsicBound_transport_iff M.smooth hx hm u hI hQ _).mpr h)
  calc
    _ ≤ D*d.natAbs^n := hZ
    _ ≤ D*(C*(1+N)^m)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ = _ := by rw [mul_pow, ←pow_mul, ←mul_assoc]

private theorem transport_back {x z : M.X} (γ : Path (M.M.point x) (M.M.point z)) {N : ℕ}
    (h : SpansAt (V.Q z) (pointGroup V.weight V.label (V.transportedFrame γ).val) N) :
    SpansAt (V.Q x) (V.markedGroup x x) N := by
  let u := V.transportChange γ
  have hi := V.transportChange_integral γ
  have he : u.reverse.act '' pointGroup V.weight V.label (V.transportedFrame γ).val = V.markedGroup x x := by
    rw [V.pointGroup_transportedFrame γ, ←image_comp,
      show u.reverse.act ∘ u.act = id from funext u.reverse_act, image_id]
  refine h.transport u.reverse ⟨hi.2, hi.1⟩ (V.polarized_transportedFrame γ).nondegenerate
    (V.polarized x x (V.covers x)).nondegenerate ?_ he
  intro s t
  change pairing (V.Q x) (u.v.mulVec s) (u.v.mulVec t) = pairing (V.Q z) s t
  have hp' : ∀ a b, pairing (V.Q z) (u.l.mulVec a) (u.l.mulVec b) = pairing (V.Q x) a b :=
    V.transportChange_isometry γ
  rw [←hp', mulVec_mulVec, mulVec_mulVec, u.lv, one_mulVec, one_mulVec]

end
end ZilberPink.Coordinates.HodgeCommutant
