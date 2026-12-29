import ZilberPink.GlobalCounts.TensorCount
import ZilberPink.HodgeHeight.Commutant
import ZilberPink.GlobalCounts.Gap
import ZilberPink.HodgeHeight.ProjectorSpan
import ZilberPink.JointDominanceCommutator

/-!
# Fourth tensor powers and projectors on Lie algebras

## Families of short Hodge endomorphisms of End(V)

The adjoint centralizer of one operator that kills the grading
controls the orbit dimension through the marked filtration.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Set EndHodge GradingProjector
open private CoupledLie.commutes_point from ZilberPink.BKUCoupledProjection
open private QuadraticLie.ad_bracket from ZilberPink.HodgeHeight.Grading
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {F : Mat r} {L M : Submodule ℂ (Mat r)}

theorem integralCommutant_of_circle (hF : Polarized w a Q F) {Y : Mat (r * r)}
    (hi : FixedSpan.Integral Y)
    (h : ∀ z : ℂ, ‖z‖ = 1 → action (torusOperator w a F z) * Y = Y * action (torusOperator w a F z)) :
    Y ∈ HodgeCommutant.integralCommutant (pointGroup w a F) := by
  have hb := action_det_ne hF.basis
  have hr (σ : ℂ ≃+* ℂ) : Y.map σ = Y := by
    ext i j
    obtain ⟨n, hn⟩ := hi i j
    simp [← hn]
  have ht (z : ℂ) (hz : z ≠ 0) : Commute Y (torusOperator 0 (label a) (action F) z) := by
    have hn := norm_ne_zero_iff.mpr hz
    have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    let t := z / (‖z‖ : ℂ)
    rw [show z = t * (‖z‖ : ℂ) from (div_mul_cancel₀ _ hc).symm, torusOperator_mul _ _ _ hb,
      torusOperator_real _ _ _ hb _ hn, zpow_zero, one_smul, mul_one,
      ← action_torusOperator w a hF.basis (show t ≠ 0 from div_ne_zero hz hc)]
    exact (h t (by simp [t, hn])).symm
  have hh := CoupledLie.commutes_point hb hr ht
  rw [← image_pointGroup w a hF.basis] at hh
  exact ⟨hi, fun T hT => (hh _ ⟨T, hT, rfl⟩).symm.eq⟩

/-- Matrices whose infinitesimal conjugation action commutes with every
endomorphism in the family. -/
def centralizer (Y : Set (Mat (r * r))) : Submodule ℂ (Mat r) where
  carrier := {X | ∀ A ∈ Y, QuadraticLie.ad X * A = A * QuadraticLie.ad X}
  zero_mem' _ _ := by simp
  add_mem' hx hz A ha := by rw [map_add, add_mul, mul_add, hx A ha, hz A ha]
  smul_mem' c _ hx A ha := by rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, hx A ha]

theorem closed_centralizer (Y : Set (Mat (r * r))) : GradingLie.Closed (centralizer Y) := by
  intro X hx Z hz A ha
  rw [QuadraticLie.ad_bracket]
  have h : Commute (QuadraticLie.ad X) A := hx A ha
  have h' : Commute (QuadraticLie.ad Z) A := hz A ha
  exact ((h.mul_left h').sub_left (h'.mul_left h)).eq

/-- Commutators with the grading land in the kernel. Projecting
off weight zero preserves the class modulo the flag stabilizer. -/
theorem centralizer_rank (hb : F.det ≠ 0) (A : Mat (r * r))
    (hc : GradingLie.Closed (L ⊓ centralizer {A})) (hg : grade w a F ∈ L ⊓ centralizer {A})
    (h₀ : A.mulVec (pack (grade w a F)) = 0)
    (hk : ∀ X, A.mulVec (pack X) = 0 → X ∈ M) :
    Filtered.rank (parabolicSpace a F) (L ⊓ centralizer {A}) ≤ Filtered.rank (parabolicSpace a F) (L ⊓ M) := by
  let R := L ⊓ M
  let K := L ⊓ centralizer {A}
  let P := parabolicSpace a F
  have hj (X : Mat r) (hX : X ∈ K) : GradeProjection.bracket (grade w a F) X ∈ K ⊓ M := by
    refine ⟨hc _ hg _ hX, ?_⟩
    have hz : X * grade w a F - grade w a F * X ∈ M := by
      apply hk
      have ht : A * EndHodge.ad X = EndHodge.ad X * A := (hX.2 A (mem_singleton A)).symm
      rw [← ad_mulVec_pack, mulVec_mulVec, ht, ← mulVec_mulVec, h₀, mulVec_zero]
    change grade w a F * X - X * grade w a F ∈ M
    simpa only [neg_sub] using M.neg_mem hz
  have he : K ≤ R ⊔ P := by
    intro X hX
    have hx := GradeProjection.off_mem_of_bracket_mem hb (R := K ⊓ M) (fun Z hZ => hj Z hZ.1) (hj X hX)
    have ht : GradeProjection.off w a F X ∈ R := ⟨hx.1.1, hx.2⟩
    exact Submodule.mem_sup.mpr ⟨_, ht, _, GradeProjection.sub_off_mem_parabolic w a hb X, add_sub_cancel _ _⟩
  have := Submodule.finrank_mono (show K ⊔ P ≤ R ⊔ P from sup_le he le_sup_right)
  have := Submodule.finrank_sup_add_finrank_inf_eq K P
  have := Submodule.finrank_sup_add_finrank_inf_eq R P
  change Filtered.rank P K ≤ Filtered.rank P R
  unfold Filtered.rank
  omega

/-! ## One fourth-order Hodge tensor from a Lie witness -/

variable {N : ℕ} {s : ℤ}

/-- A single integral Hodge endomorphism of End(V) suffices. Its
length is at most the projector cutoff times the lattice rank.
Use the identity if the projector vanishes so that in positive
rank the endomorphism always has nonzero trace. -/
theorem single_of_witness (hF : Polarized w a Q F) (T : LieWitness w a Q F N s) :
    ∃ Y ∈ HodgeCommutant.integralCommutant (pointGroup w a F),
      (0 < r → Y.trace ≠ 0) ∧
      (pairing (form (form Q)) (pack Y) (pack Y)).re ≤ ((N * r : ℕ) : ℝ)^2 ∧
      ∀ U : Mat (r * r), U * Y = Y * U ↔ U * T.P.val = T.P.val * U := by
  obtain ⟨d, hd, hN, hi⟩ := T.clears
  by_cases hz : T.P.val.trace = 0
  · have he : T.P.val = 0 := by
      rw [T.P.trace, Nat.cast_eq_zero] at hz
      refine Matrix.ext_iff_mulVec.mpr fun x => ?_
      rw [zero_mulVec]
      exact (Submodule.finrank_eq_zero.mp hz).le (T.P.lands x)
    have h₁ : FixedSpan.Integral (1 : Mat (r * r)) := by
      intro i j
      refine ⟨if i = j then 1 else 0, ?_⟩
      simp [Matrix.one_apply, apply_ite]
    refine ⟨1, ⟨h₁, by simp⟩, ?_, ?_, by simp [he]⟩
    · intro hr
      simpa using Nat.ne_of_gt (Nat.mul_pos hr hr)
    · have had : Adj (form Q) (1 : Mat (r * r)) := by simp [Adj]
      rw [pairing_eq_dotProduct, adjoint_pack (EndHodge.polarized hF) had, pack_trace,
        one_mul, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, ← Nat.cast_pow, Nat.cast_le]
      have hn : 1 ≤ N := (Int.natAbs_pos.mpr hd).trans_le hN
      rw [← pow_two]
      exact Nat.pow_le_pow_left (le_mul_of_one_le_left' hn) _
  have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  let Y := (d : ℂ) • T.P.val
  have hY : Y ∈ HodgeCommutant.integralCommutant (pointGroup w a F) := by
    apply integralCommutant_of_circle hF hi
    intro z h
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
    rw [Matrix.mul_smul, Matrix.smul_mul, action_torusOperator w a hF.basis hn,
      (T.P.commute hF T.rational T.closed T.contains z hn).eq]
  have hc (U : Mat (r * r)) : U * Y = Y * U ↔ U * T.P.val = T.P.val * U := by
    rw [show Y = (d : ℂ) • T.P.val from rfl, Matrix.mul_smul, Matrix.smul_mul]
    exact (smul_right_injective _ hd').eq_iff
  refine ⟨Y, hY, fun _ => ?_, ?_, hc⟩
  · simpa only [Y, trace_smul, smul_eq_mul] using mul_ne_zero hd' hz
  · have hh := RationalAdvance.projector_norm hF T.P d
    rw [vector, Tensor.pair_singleWord] at hh
    exact hh.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.mul_le_mul_right r hN)) _)

end
end ZilberPink.Coordinates.HodgeTensors

/-! A similitude normalizing the witness Lie space preserves its projector. -/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix EndHodge GradingProjector
open private HodgeCommutant.commute_proj from ZilberPink.HodgeHeight.ProjectorSpan
noncomputable section

variable {r N : ℕ} {w s : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {F U : Mat r}

theorem normalizer_commutes (T : LieWitness w a Q F N s) (hF : Polarized w a Q F)
    (hu : U ∈ similitudeGroup Q) (hn : U ∈ normalizer T.L) :
    action U * T.P.val = T.P.val * action U := by
  obtain ⟨hd, c, hc, he⟩ := hu
  let R := (form Q).map (algebraMap ℚ ℂ)
  have hiso : (action U).transpose * R * action U = R := by
    unfold R
    rw [form_map hF.nondegenerate, ← action_transpose, ← action_mul, ← action_mul,
      he, action_smul hF.form_unit.ne_zero hc]
  have hadj : R * action U = (action U⁻¹).transpose * R := by
    nth_rw 2 [← hiso]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, ← action_mul,
      U.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), action_one, transpose_one, one_mul]
  have stable (A : Mat r) (ha : A ∈ normalizer T.L) :
      Set.MapsTo (action A).mulVec (subspace T.L) (subspace T.L) := by
    intro v hv
    change unpack ((pair A A⁻¹).mulVec v) ∈ T.L
    rw [unpack_mulVec]
    exact ha.2 _ hv
  exact (HodgeCommutant.commute_proj T.P (polarized hF).form_unit _ _ hadj
    (stable U hn) (stable U⁻¹ (inv_mem_normalizer hn))).symm

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## A homogeneous four-slot line in the original lattice

The second and third slots of End(End(V)) are duals of V. Raise
both indices by the inverse polarization. Similitudes then act
with an extra factor equal to the square of the multiplier.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Set EndHodge Segre
noncomputable section
variable {r : ℕ}
local notation "J" => (r * r) * (r * r)
local notation "W" => Tensor.Word r 4 1

private def four {K : Type*} [CommRing K] (A B C D : Matrix (Fin r) (Fin r) K) :=
  pair (pair A B.transpose) (pair C D.transpose).transpose

private theorem four_mul (A B C D X Y Z T : Mat r) :
    four A B C D * four X Y Z T = four (A * X) (B * Y) (C * Z) (D * T) := by
  simp only [four, EndHodge.pair_mul, ← transpose_mul]

private theorem four_transpose (A B C D : Mat r) :
    (four A B C D).transpose = four A.transpose B.transpose C.transpose D.transpose := by
  simp only [four, pair_transpose]

private theorem four_action (A : Mat r) (h : A.det ≠ 0) :
    action (action A) = four A A⁻¹.transpose A⁻¹.transpose A := by
  rw [action, ← action_inv h, action, action, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]
  simp only [four, pair_transpose, transpose_transpose]

private theorem four_scale (c : ℂ) (A B C D : Mat r) :
    four A (c • B) (c • C) D = c^2 • four A B C D := by
  ext i j
  simp only [four, pair, submatrix_apply, transpose_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private def raise (q : Mat r) := four 1 q⁻¹ q⁻¹ 1

private theorem raise_injective (q : Mat r) (hq : IsUnit q.det) :
    Function.Injective (raise q).mulVec := by
  have he : four 1 q q 1 * raise q = 1 := by
    rw [raise, four_mul, mul_nonsing_inv _ hq, one_mul]
    simp only [four, transpose_one, pair_one]
  exact Function.LeftInverse.injective (g := (four 1 q q 1).mulVec)
    (fun x => by rw [mulVec_mulVec, he, one_mulVec])

private theorem raise_metric (q : Mat r) (hq : IsUnit q.det) :
    (raise q).transpose * four q q q q * raise q = action (action q) := by
  rw [four_action q hq.ne_zero, raise, four_transpose, four_mul, four_mul]
  simp only [transpose_one, one_mul, mul_one, mul_assoc, mul_nonsing_inv _ hq]

private theorem raise_action (q T : Mat r) (hq : IsUnit q.det) (ht : IsUnit T.det) (c : ℂ)
    (he : T.transpose * q * T = c • q) :
    four T T T T * raise q = c^2 • (raise q * action (action T)) := by
  have h₁ : q * T = c • (T⁻¹.transpose * q) := by
    have h : T⁻¹.transpose * (T.transpose * q * T) = T⁻¹.transpose * (c • q) :=
      congrArg (T⁻¹.transpose * ·) he
    rwa [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ ht, transpose_one,
      one_mul, Matrix.mul_smul] at h
  have h₂ : T * q⁻¹ = c • (q⁻¹ * T⁻¹.transpose) := by
    calc
      _ = q⁻¹ * (q * T) * q⁻¹ := by rw [← mul_assoc, nonsing_inv_mul _ hq, one_mul]
      _ = _ := by rw [h₁, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, mul_assoc _ q,
        mul_nonsing_inv _ hq, mul_one]
  rw [raise, four_action T ht.ne_zero, four_mul, four_mul, h₂, one_mul, mul_one, four_scale]

/-! ## Embedding the four indices in one padded word -/

private def positions (i : Fin J) : Fin 4 → Fin r :=
  let a := finProdFinEquiv.symm (finProdFinEquiv.symm i).1
  let b := finProdFinEquiv.symm (finProdFinEquiv.symm i).2
  ![a.1, a.2, b.1, b.2]

private def address (i : Fin J) : W := fun _ => (fun j => some (positions i j), fun _ => none)

private theorem exists_positions (p : Fin 4 → Fin r) : ∃ i, positions i = p := by
  refine ⟨index (index (p 0) (p 1)) (index (p 2) (p 3)), ?_⟩
  simp only [positions, index, Equiv.symm_apply_apply]
  funext j
  fin_cases j <;> rfl

private theorem address_injective : Function.Injective (address (r := r)) := by
  intro i j h
  have he (k : Fin 4) : positions i k = positions j k :=
    Option.some_injective _ (congrArg (fun s : W => (s 0).1 k) h)
  exact finProdFinEquiv.symm.injective (Prod.ext
    (finProdFinEquiv.symm.injective (Prod.ext (he 0) (he 1)))
    (finProdFinEquiv.symm.injective (Prod.ext (he 2) (he 3))))

private def embed (v : Vec J) : W → ℂ := ∑ i, Pi.single (address i) (v i)

private theorem embed_at (v : Vec J) (i : Fin J) : embed v (address i) = v i := by
  simp [embed, Pi.single_apply, address_injective.eq_iff]

private theorem embed_other (v : Vec J) {s : W} (hs : s ∉ range address) : embed v s = 0 := by
  have he (i : Fin J) : s ≠ address i := fun h => hs ⟨i, h.symm⟩
  simp [embed, he]

private theorem embed_injective : Function.Injective (embed (r := r)) := by
  intro u v h
  funext i
  simpa only [embed_at] using congrFun h (address i)

private theorem embed_smul (c : ℂ) (v : Vec J) : embed (c • v) = c • embed v := by
  funext s
  by_cases h : s ∈ range address
  · obtain ⟨i, rfl⟩ := h
    simp only [embed_at, Pi.smul_apply]
  simp only [embed_other _ h, Pi.smul_apply, smul_zero]

private theorem rho_at (T : Mat r) (i j : Fin J) :
    Tensor.rho 4 1 T (address i) (address j) = four T T T T i j := by
  simp [Tensor.rho, Plucker.power, Stack.block, Tensor.act, Tensor.pad, address, positions,
    Fin.prod_univ_four, four, pair, mul_assoc]

private theorem rho_other (T : Mat r) {s : W} (hs : s ∉ range address) (j : Fin J) :
    Tensor.rho 4 1 T s (address j) = 0 := by
  simp only [Tensor.rho, Plucker.power, Fin.prod_univ_one, Stack.block, address, Tensor.act]
  split
  next he =>
    by_contra! h
    have hp (k : Fin 4) : ∃ i : Fin r, some i = (s 0).1 k := by
      have hk := Finset.prod_ne_zero_iff.mp h k (Finset.mem_univ k)
      cases h₀ : (s 0).1 k with
      | none => simp [Tensor.pad, h₀] at hk
      | some i => exact ⟨i, rfl⟩
    choose p hp using hp
    obtain ⟨i, hi⟩ := exists_positions p
    apply hs
    refine ⟨i, funext fun k => ?_⟩
    rw [Subsingleton.elim k 0, address, hi]
    exact Prod.ext (funext hp) he.symm
  next => rfl

private theorem embed_action (T : Mat r) (v : Vec J) :
    (Tensor.rho 4 1 T).mulVec (embed v) = embed ((four T T T T).mulVec v) := by
  funext s
  have he : (Tensor.rho 4 1 T).mulVec (embed v) s = ∑ j, Tensor.rho 4 1 T s (address j) * v j := by
    change dotProduct (Tensor.rho 4 1 T s) (∑ i, Pi.single (address i) (v i)) = _
    simp only [dotProduct_sum, dotProduct_single]
  rw [he]
  by_cases hs : s ∈ range address
  · obtain ⟨i, rfl⟩ := hs
    rw [embed_at]
    simp_rw [rho_at]
    rfl
  simp only [rho_other _ hs, zero_mul, Finset.sum_const_zero, embed_other _ hs]

private theorem embed_integral {v : Vec J} (hv : Tensor.IntegralVec v) : Tensor.IntegralVec (embed v) := by
  intro s
  by_cases h : s ∈ range address
  · obtain ⟨i, rfl⟩ := h
    rw [embed_at]
    exact hv i
  exact ⟨0, by rw [embed_other _ h, Int.cast_zero]⟩

/-- The support lies in one copy of the ordinary fourth tensor power. -/
def OrdinaryFourth (v : W → ℂ) : Prop :=
  ∀ s, v s ≠ 0 → ∃ p : Fin 4 → Fin r, s = fun _ => (fun j => some (p j), fun _ => none)

theorem OrdinaryFourth.degree {v : W → ℂ} (h : OrdinaryFourth v) {s : W} (hs : v s ≠ 0) :
    Tensor.degree s = 4 := by
  obtain ⟨p, rfl⟩ := h s hs
  simp [Tensor.degree]

private theorem ordinary_embed (v : Vec J) : OrdinaryFourth (embed v) := by
  intro s h
  obtain ⟨i, rfl⟩ : s ∈ range address := by by_contra hn; exact h (embed_other _ hn)
  exact ⟨positions i, rfl⟩

/-! ## Clearing the two raised indices -/

variable (Q : Matrix (Fin r) (Fin r) ℚ)
local notation "q" => Q.map (algebraMap ℚ ℂ)

private theorem clear_raise (hq : Q.det ≠ 0) :
    ∃ b : ℤ, b ≠ 0 ∧ FixedSpan.Integral ((b : ℂ) • raise q) := by
  let A := four 1 Q⁻¹ Q⁻¹ 1
  have he : A.map (algebraMap ℚ ℂ) = raise q := by
    simp only [A, four, raise, pair_map, transpose_map, EndHodge.map_inv _ hq, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun z : Fin J × Fin J => A z.1 z.2)
  refine ⟨b, nonZeroDivisors.ne_zero b.property, fun i j => ?_⟩
  obtain ⟨k, hk⟩ := hb (i, j)
  have h : (k : ℚ) = (b : ℤ) * A i j := by simpa [zsmul_eq_mul] using hk
  rw [← he]
  refine ⟨k, ?_⟩
  change (k : ℂ) = ((b : ℤ) : ℂ) * (A i j : ℂ)
  exact_mod_cast h

private theorem embed_pair (u v : Vec J) :
    Tensor.pair 4 1 Q (embed u) (embed v) = u ⬝ᵥ (four q q q q).mulVec v := by
  rw [Tensor.pair, embed_action]
  nth_rw 1 [embed]
  simp only [sum_dotProduct, single_dotProduct, embed_at]
  rfl

private def lift (b : ℤ) (v : Vec J) := embed ((b : ℂ) • (raise q).mulVec v)

private theorem lift_smul (b : ℤ) (v : Vec J) (c : ℂ) :
    lift Q b (c • v) = c • lift Q b v := by
  rw [lift, mulVec_smul, smul_comm (b : ℂ) c, embed_smul, lift]

private theorem lift_injective (hq : IsUnit (q).det) {b : ℤ} (hb : b ≠ 0) :
    Function.Injective (lift Q b) :=
  fun _ _ h => raise_injective _ hq (smul_right_injective _ (Int.cast_ne_zero.mpr hb) (embed_injective h))

private theorem lift_pair (hq : Q.det ≠ 0) (hu : IsUnit (q).det) (b : ℤ) (v : Vec J) :
    Tensor.pair 4 1 Q (lift Q b v) (lift Q b v) = (b.natAbs : ℂ)^2 * pairing (form (form Q)) v v := by
  have hd : (b : ℂ)^2 = (b.natAbs : ℂ)^2 := by
    have hf : b^2 = (b.natAbs : ℤ)^2 := by rw [Int.natCast_natAbs, sq_abs]
    simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℂ)) hf
  rw [lift, embed_pair, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← pow_two, hd,
    pairing_eq_dotProduct, form_map (form_det_ne hq), form_map hq, ← raise_metric _ hu,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

private theorem lift_action (hq : IsUnit (q).det) (b : ℤ) (v : Vec J) {T : Mat r} (ht : T ∈ similitudeGroup Q) :
    ∃ c : ℂ, c ≠ 0 ∧ (Tensor.rho 4 1 T).mulVec (lift Q b v) = lift Q b (c • (action (action T)).mulVec v) := by
  obtain ⟨ht, c, hc, he⟩ := ht
  refine ⟨c^2, pow_ne_zero _ hc, ?_⟩
  rw [lift, embed_action, mulVec_smul, mulVec_mulVec, raise_action _ _ hq (isUnit_iff_ne_zero.mpr ht) c he,
    smul_mulVec, ← mulVec_mulVec, lift, mulVec_smul]

/-! ## Inside the similitudes, nonzero trace turns a line test into commutation -/

private theorem lift_stabilizer (hq : IsUnit (q).det) {b : ℤ} (hb : b ≠ 0)
    (Y : Mat (r * r)) (hy : Y.trace ≠ 0) {T : Mat r} (ht : T ∈ similitudeGroup Q) :
    T ∈ PointSeparator.stabilizer (lift Q b (pack Y)) ↔ action T * Y = Y * action T := by
  obtain ⟨c, hc, he⟩ := lift_action Q hq b (pack Y) ht
  let U := action T
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr (action_det_ne ht.1)
  constructor
  · rintro ⟨_, d, _, hd⟩
    rw [he, ← lift_smul] at hd
    have ha := lift_injective Q hq hb hd
    have ht' : c • (U * Y * U⁻¹) = d • Y := by
      have h := congrArg (unpackEquiv (r * r)) ha
      rw [map_smul, map_smul] at h
      change c • unpack ((pair U U⁻¹).mulVec (pack Y)) = d • unpack (pack Y) at h
      rwa [unpack_mulVec, unpack_pack] at h
    have hh := congrArg Matrix.trace ht'
    rw [trace_smul, trace_smul, trace_mul_comm (U * Y), ← mul_assoc,
      nonsing_inv_mul _ hu, one_mul, smul_eq_mul, smul_eq_mul] at hh
    rw [← mul_right_cancel₀ hy hh] at ht'
    have h := congrArg (· * U) (smul_right_injective _ hc ht')
    exact (nonsing_inv_mul_cancel_right _ _ hu).symm.trans h
  intro hh
  refine ⟨ht.1, c, hc, ?_⟩
  have ha : (action U).mulVec (pack Y) = pack Y := by
    apply (unpackEquiv (r * r)).injective
    change unpack ((pair U U⁻¹).mulVec (pack Y)) = unpack (pack Y)
    rw [unpack_mulVec, unpack_pack, show U * Y = Y * U from hh, mul_assoc, mul_nonsing_inv _ hu, mul_one]
  rw [he, ha, lift_smul]

/-- The scale is fixed by the rational polarization. In every rational
subgroup of its similitudes, the Lie algebra stabilizing the line
acts on End(V) by operators commuting with the given endomorphism. -/
theorem fourth_of_endomorphism :
    ∃ C : ℕ, 0 < C ∧ ∀ {w a F}, Polarized w a Q F →
      ∀ Y ∈ HodgeCommutant.integralCommutant (pointGroup w a F), Y.trace ≠ 0 →
      ∃ (v : W → ℂ) (hi : Tensor.IntegralVec v) (hn : v ≠ 0),
        OrdinaryFourth v ∧ hodgeTorus w a F ⊆ PointSeparator.stabilizer v ∧
        Tensor.pair 4 1 Q v v = (C : ℂ)^2 * pairing (form (form Q)) (pack Y) (pack Y) ∧
        (∀ U ∈ similitudeGroup Q, U ∈ PointSeparator.stabilizer v ↔ action U * Y = Y * action U) ∧
        ∀ {G : Set (Mat r)} (hG : RationalGroup G), G ⊆ similitudeGroup Q →
          lieSpace hG ⊓ lieSpace (PointSeparator.rational_stabilizer hi hn) ≤ centralizer {Y} := by
  by_cases hq : Q.det = 0
  · exact ⟨1, by decide, fun {_ _ _} hF => (hF.nondegenerate hq).elim⟩
  obtain ⟨b, hb, hi⟩ := clear_raise Q hq
  refine ⟨b.natAbs, Int.natAbs_pos.mpr hb, ?_⟩
  intro w a F hF Y hY hy
  let v := lift Q b (pack Y)
  have hv : Tensor.IntegralVec v := by
    apply embed_integral
    rw [← smul_mulVec]
    exact (show Tensor.IntegralVec (pack Y) from fun _ => hY.1 _ _).mulVec hi
  have hn : v ≠ 0 := by
    intro h
    have hz : lift Q b 0 = 0 := by simpa using lift_smul Q b (pack Y) 0
    have he := lift_injective Q hF.form_unit hb (h.trans hz.symm)
    have : Y = 0 := (unpackEquiv (r * r)).symm.map_eq_zero_iff.mp he
    simp [this] at hy
  refine ⟨v, hv, hn, ordinary_embed _, ?_, lift_pair Q hq hF.form_unit b (pack Y),
    fun _ ht => lift_stabilizer Q hF.form_unit hb Y hy ht, ?_⟩
  · intro T ht
    have h := torus_le_pointGroup w a F ht
    exact (lift_stabilizer Q hF.form_unit hb Y hy (pointGroup_le_similitudeGroup hF h)).mpr (hY.2 T h)
  intro G hG hg
  rw [← RationalGroup.lieSpace_inter]
  intro X hX Z hZ
  rw [mem_singleton_iff.mp hZ]
  exact Arithmetic.commutes_on_span Y (s := action '' (G ∩ PointSeparator.stabilizer v))
    (by rintro _ ⟨T, ⟨ht, hs⟩, rfl⟩; exact (lift_stabilizer Q hF.form_unit hb Y hy (hg ht)).mp hs)
    (QuadraticLie.lie_le (hG.inter (PointSeparator.rational_stabilizer hv hn)) hX)

/-- Only the padded scalar is available in rank zero. -/
theorem fourth_zero (w : ℤ) (a : Fin 0 → ℤ) (Q' : Matrix (Fin 0) (Fin 0) ℚ) (F : Mat 0)
    {N : ℕ} (hh : 1 ≤ N) :
    ∃ v : Tensor.Word 0 4 1 → ℂ, Tensor.IntegralVec v ∧ v ≠ 0 ∧
      hodgeTorus w a F ⊆ PointSeparator.stabilizer v ∧
      (Tensor.pair 4 1 Q' v v).re ≤ (N : ℝ)^2 := by
  let j : Tensor.Word 0 4 1 := fun _ => (fun _ => none, fun _ => none)
  let v : Tensor.Word 0 4 1 → ℂ := Pi.single j 1
  have hi : Tensor.IntegralVec v := by
    intro k
    refine ⟨if k = j then 1 else 0, ?_⟩
    simp [v, Pi.single_apply, apply_ite]
  have hn : v ≠ 0 := by intro h; simpa [v] using congrFun h j
  refine ⟨v, hi, hn, ?_, ?_⟩
  · intro A _
    rw [Subsingleton.elim A 1]
    exact (PointSeparator.rational_stabilizer hi hn).one_mem
  · rw [Tensor.pair, Subsingleton.elim (Q'.map (algebraMap ℚ ℂ)) 1, Tensor.rho_one, one_mulVec]
    simpa [v] using one_le_pow₀ (Nat.one_le_cast.mpr hh : (1 : ℝ) ≤ N) (n := 2)

/-- Inside the similitudes the line detects exactly the normalizer
of the Lie algebra of the witness. -/
theorem fourth_normalizing :
    ∃ C : ℕ, 0 < C ∧ ∀ {w a F N s}, Polarized w a Q F → ∀ T : GradingProjector.LieWitness w a Q F N s,
      ∃ v : W → ℂ, Tensor.IntegralVec v ∧ v ≠ 0 ∧
        (0 < r → OrdinaryFourth v) ∧ hodgeTorus w a F ⊆ PointSeparator.stabilizer v ∧
        (Tensor.pair 4 1 Q v v).re ≤ ((C * N : ℕ) : ℝ)^2 ∧
        ∀ U ∈ similitudeGroup Q, U ∈ PointSeparator.stabilizer v ↔ U ∈ normalizer T.L := by
  by_cases hr : r = 0
  · subst r
    refine ⟨1, by decide, ?_⟩
    intro w a F N s hF T
    obtain ⟨d, hd, hN, _⟩ := T.clears
    obtain ⟨v, hv, hn, hg, hl⟩ := fourth_zero w a Q F ((Int.natAbs_pos.mpr hd).trans_le hN)
    refine ⟨v, hv, hn, by simp, hg, by simpa using hl, ?_⟩
    intro U _
    rw [Subsingleton.elim U 1]
    exact iff_of_true (PointSeparator.rational_stabilizer hv hn).one_mem (rational_normalizer T.rational).one_mem
  obtain ⟨B, hB, h⟩ := fourth_of_endomorphism Q
  refine ⟨B * r, Nat.mul_pos hB (Nat.pos_of_ne_zero hr), ?_⟩
  intro w a F N s hF T
  obtain ⟨Y, hY, ht, hlen, hP⟩ := single_of_witness hF T
  obtain ⟨v, hi, hn, ho, hg, he, hcom, _⟩ := h hF Y hY (ht (Nat.pos_of_ne_zero hr))
  refine ⟨v, hi, hn, fun _ => ho, hg, ?_, ?_⟩
  · rw [he, ← Nat.cast_pow, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    refine (mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg _)).trans_eq ?_
    push_cast
    ring
  intro U hU
  rw [hcom U hU, hP]
  refine ⟨fun hc => ⟨hU.1, fun X hx => ?_⟩, normalizer_commutes T hF hU⟩
  have hf : pack X ∈ subspace T.L := by rwa [mem_subspace, unpack_pack]
  have hk := T.P.lands ((action U).mulVec (pack X))
  rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, T.P.fixes _ hf] at hk
  change unpack ((pair U U⁻¹).mulVec (pack X)) ∈ T.L at hk
  rwa [unpack_mulVec, unpack_pack] at hk

/-- The length of a single line in format (4, 1) grows at most
linearly with the projector cutoff. In positive rank it uses four
ordinary slots. In rank zero only the padded scalar is available. -/
theorem fourth_of_witness :
    ∃ C : ℕ, 0 < C ∧ ∀ {w a F N s}, Polarized w a Q F → GradingProjector.LieWitness w a Q F N s →
      ∃ (v : W → ℂ) (hi : Tensor.IntegralVec v) (hn : v ≠ 0),
        (0 < r → OrdinaryFourth v) ∧ hodgeTorus w a F ⊆ PointSeparator.stabilizer v ∧
        (Tensor.pair 4 1 Q v v).re ≤ ((C * N : ℕ) : ℝ)^2 ∧
        ∀ {G : Set (Mat r)} (hG : RationalGroup G), G ⊆ similitudeGroup Q →
          Filtered.rank (parabolicSpace a F) (lieSpace hG ⊓ lieSpace (PointSeparator.rational_stabilizer hi hn)) ≤ s := by
  obtain ⟨C, hc, h⟩ := fourth_normalizing Q
  refine ⟨C, hc, ?_⟩
  intro w a F N s hF T
  obtain ⟨v, hi, hn, ho, ht, hl, hnorm⟩ := h hF T
  refine ⟨v, hi, hn, ho, ht, hl, ?_⟩
  intro G hG hQ
  rw [← RationalGroup.lieSpace_inter]
  refine (GradeProjection.rank_le_of_normalizes hF.basis T.contains T.closed ?_).trans T.rank_le
  intro X hx
  exact lie_normalizer_iff.mp (lieSpace_mono _ (rational_normalizer T.rational)
    (fun _ hy => (hnorm _ (hQ hy.1)).mp hy.2) hx)

end
end ZilberPink.Coordinates.HodgeTensors
