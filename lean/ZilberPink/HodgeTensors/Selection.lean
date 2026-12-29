import ZilberPink.GridSampling
import ZilberPink.QKTorsion
import ZilberPink.HodgeHeight.Orders
import ZilberPink.HodgeTensors.Contractions

/-!
# A single Hodge line with a quadratic length bound

## Small integer coefficients for a centralizer test

A nonzero minor of the commutator map on the given subspace
stays nonzero somewhere on a finite grid. Its total degree is
bounded by the dimension of that subspace.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Module Set EndHodge
open private Separation.degree_minor from ZilberPink.QKTorsion
noncomputable section

variable {r m a b : ℕ}

private theorem pencil_rank (L : Mat r →ₗ[ℂ] Matrix (Fin a) (Fin b) ℂ)
    (Y : Fin m → Mat r) {Z : Mat r} (hz : Z ∈ Submodule.span ℂ (range Y)) :
    ∃ k : Fin m → ℕ, (∀ i, k i ≤ b) ∧ (L Z).rank ≤ (L (∑ i, (k i : ℂ) • Y i)).rank := by
  classical
  let n := (L Z).rank
  obtain ⟨u, v, hd⟩ := (FlagRank.rank_iff_minor (L Z) n).mp le_rfl
  let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℂ) := fun i j =>
    ∑ t, MvPolynomial.X t * MvPolynomial.C (L (Y t) (u i) (v j))
  have he (x : Fin m → ℂ) :
      MvPolynomial.eval x P.det = ((L (∑ t, x t • Y t)).submatrix u v).det := by
    rw [(MvPolynomial.eval x).map_det]
    congr 1
    ext i j
    change MvPolynomial.eval x (P i j) = L (∑ t, x t • Y t) (u i) (v j)
    simp only [P, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hp : P.det ≠ 0 := by
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
    intro h
    have hh := he x
    rw [h, map_zero, hx] at hh
    exact hd hh.symm
  have hh : P.det.totalDegree ≤ 1 * n := by
    refine Separation.degree_minor fun i j => MvPolynomial.totalDegree_finsetSum_le fun t _ => ?_
    exact (MvPolynomial.totalDegree_mul ..).trans (by simp)
  let S := (Finset.range (b + 1)).image (fun i : ℕ => (i : ℂ))
  have hs : P.det.totalDegree < S.card := by
    rw [show S.card = b + 1 by simp [S, Finset.card_image_of_injective _ Nat.cast_injective]]
    exact hh.trans_lt (by simpa [n] using Nat.lt_succ_of_le (L Z).rank_le_width)
  obtain ⟨x, hx, h⟩ := GridSampling.exists_on_grid {P.det} (by simpa) (fun _ => S) (by simp [hs])
  choose k hk heq using fun i => Finset.mem_image.mp (hx i)
  refine ⟨k, fun i => Nat.le_of_lt_succ (Finset.mem_range.mp (hk i)), ?_⟩
  simp only [heq]
  exact (FlagRank.rank_iff_minor _ n).mpr ⟨u, v, (he x) ▸ h _ (Finset.mem_singleton_self _)⟩

local notation "E" => Mat (r * r)
local notation "N" => (r * r) * (r * r)

private def test (A : E) : Mat r →ₗ[ℂ] Vec (N) :=
  (unpackEquiv (r * r)).symm.toLinearMap.comp
    ((LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A).comp QuadraticLie.ad)

private theorem test_ker (A : E) : (test A).ker = centralizer {A} := by
  ext X
  change pack (QuadraticLie.ad X * A - A * QuadraticLie.ad X) = 0 ↔
    ∀ B ∈ ({A} : Set E), QuadraticLie.ad X * B = B * QuadraticLie.ad X
  simp only [Set.mem_singleton_iff, forall_eq]
  exact (unpackEquiv (r * r)).symm.map_eq_zero_iff.trans sub_eq_zero

private def columns (u : Fin b → Mat r) : E →ₗ[ℂ] Matrix (Fin (N)) (Fin b) ℂ where
  toFun A i j := test A (u j) i
  map_add' A B := by
    ext i j
    change pack (_ * (A + B) - (A + B) * _) i = _
    rw [mul_add, add_mul, add_sub_add_comm]
    rfl
  map_smul' c A := by
    ext i j
    change pack (_ * (c • A) - (c • A) * _) i = _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rfl

/-- An integer combination matches or improves the given centralizer
dimension on the fixed subspace. -/
theorem small_combination (U : Submodule ℂ (Mat r)) (Y : Fin m → E)
    {Z : E} (hz : Z ∈ Submodule.span ℂ (range Y)) :
    ∃ k : Fin m → ℕ, (∀ i, k i ≤ r * r + 1) ∧
      finrank ℂ ↥(U ⊓ centralizer {∑ i, (k i : ℂ) • Y i}) ≤ finrank ℂ ↥(U ⊓ centralizer {Z}) := by
  obtain ⟨u, _, hu, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (U : Set (Mat r))
  have hu' : Submodule.span ℂ (range u) = U := hu.trans (Submodule.span_eq U)
  have he (A : E) : (columns u A).rank + finrank ℂ ↥(U ⊓ centralizer {A}) = finrank ℂ U := by
    rw [Matrix.rank_eq_finrank_span_cols, show (columns u A).col = test A ∘ u from rfl,
      range_comp, ← Submodule.map_span, hu', ← test_ker]
    exact Filtered.map_add_kernel _ _
  obtain ⟨k, hk, h⟩ := pencil_rank (columns u) Y hz
  have hb : finrank ℂ (Submodule.span ℂ (U : Set (Mat r))) ≤ r * r := by
    simpa [Mat, Module.finrank_matrix] using (Submodule.span ℂ (U : Set (Mat r))).finrank_le
  refine ⟨k, fun i => (hk i).trans (hb.trans (Nat.le_succ _)), ?_⟩
  have := he (∑ i, (k i : ℂ) • Y i)
  have := he Z
  omega

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Filtered rank of centralizers

For a space stable under the commutator with the grading, the
negative weights represent its quotient by the induced filtration.
No reality condition is needed.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Set Module HorizontalDimension
open private GradeProjection.lower_bounds from ZilberPink.PeriodBounds.Witnesses
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {F : Mat r}
  {L K : Submodule ℂ (Mat r)}
local notation "N" => GradeProjection.negative w a F

theorem rank_negative (hF : F.det ≠ 0) (hK : Normalizes K (grade w a F)) :
    Filtered.rank (parabolicSpace a F) K = (finrank ℂ ↥(N ⊓ K) : ℤ) := by
  rw [inf_comm]
  have h := GradeProjection.lower_bounds w a hF K
  exact le_antisymm (h.2 hK) h.1

private theorem rank_centralizer (hF : F.det ≠ 0) (hc : GradingLie.Closed L) (hg : grade w a F ∈ L)
    {Y : Set (Mat (r * r))} (hY : grade w a F ∈ centralizer Y)
    {Z : Mat (r * r)} (hZ : Z ∈ Submodule.span ℂ Y) :
    Filtered.rank (parabolicSpace a F) (L ⊓ centralizer {Z}) =
      (finrank ℂ ↥((N ⊓ L) ⊓ centralizer {Z}) : ℤ) := by
  have hz : grade w a F ∈ centralizer {Z} := by
    rintro _ rfl
    exact (Arithmetic.commutes_on_span _ (fun A hA => (hY A hA).symm) hZ).symm
  rw [inf_assoc]
  exact rank_negative hF (fun X hx => ⟨hc _ hg _ hx.1, closed_centralizer {Z} _ hz _ hx.2⟩)

/-- A bounded nonnegative integer combination achieves at most the
filtered rank of the given complex linear combination. -/
theorem exists_integer_combination {m : ℕ} (hF : F.det ≠ 0)
    (hc : GradingLie.Closed L) (hg : grade w a F ∈ L)
    (Y : Fin m → Mat (r * r)) (hY : grade w a F ∈ centralizer (range Y))
    {Z : Mat (r * r)} (hZ : Z ∈ Submodule.span ℂ (range Y)) :
    ∃ k : Fin m → ℕ, (∀ i, k i ≤ r * r + 1) ∧
      Filtered.rank (parabolicSpace a F) (L ⊓ centralizer {∑ i, (k i : ℂ) • Y i}) ≤
        Filtered.rank (parabolicSpace a F) (L ⊓ centralizer {Z}) := by
  obtain ⟨k, hk, ht⟩ := small_combination (N ⊓ L) Y hZ
  refine ⟨k, hk, ?_⟩
  have hs : (∑ i, (k i : ℂ) • Y i) ∈ Submodule.span ℂ (range Y) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  rw [rank_centralizer hF hc hg hY hs, rank_centralizer hF hc hg hY hZ]
  exact Int.ofNat_le.mpr ht

end
end ZilberPink.Coordinates.HodgeTensors

/-! ## Weighted sums of short Hodge endomorphisms -/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Set EndHodge GradingProjector HodgeCommutant
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}
local notation "J" => (r * r) * (r * r)
local notation "G" => pointGroup w a F

/-- The polarization is the square of a Euclidean norm on integral
Hodge endomorphisms. This lets us use the triangle inequality. -/
private theorem length_norm (hF : Polarized w a Q F) :
    ∃ f : Mat (r * r) →ₗ[ℂ] EuclideanSpace ℂ (Fin J),
      ∀ Y ∈ integralCommutant G, ‖f Y‖^2 = (pairing (form (form Q)) (pack Y) (pack Y)).re := by
  obtain ⟨U, _, _, he, _⟩ := Intrinsic.frame (EndHodge.polarized (EndHodge.polarized hF))
  let f := (EuclideanSpace.equiv (Fin J) ℂ).symm.toLinearEquiv.toLinearMap.comp
    (U.mulVecLin.comp (unpackEquiv (r * r)).symm.toLinearMap)
  refine ⟨f, fun Y hY => ?_⟩
  have hw := fixed (rational_pointGroup w a F hF.basis) hY
    (torus_le_pointGroup w a F (torusOperator_mem w a F hF.basis Complex.I_ne_zero))
  rw [action_torusOperator _ _ hF.basis Complex.I_ne_zero,
    action_torusOperator _ _ (action_det_ne hF.basis) Complex.I_ne_zero] at hw
  have hi : Tensor.IntegralVec (pack Y) := fun _ => hY.1 _ _
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ i, ‖U.mulVec (pack Y) i‖^2 = _
  rw [← Intrinsic.gram_size, he, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
    hw, hi.real, pairing_eq_dotProduct]

def sumBound (r : ℕ) : ℕ := r * r * (r * r) * (r * r + 1) + r + 1

/-- Adding the identity if the trace vanishes preserves the
infinitesimal centralizer and costs at most the lattice rank. -/
theorem sum_nonzero_trace (hF : Polarized w a Q F) (hr : 0 < r) {m H : ℕ}
    (Y : Fin m → Mat (r * r)) (hm : m ≤ J) (hY : ∀ i, Y i ∈ integralCommutant G)
    (hy : ∀ i, (pairing (form (form Q)) (pack (Y i)) (pack (Y i))).re ≤ (H : ℝ)^2)
    (hH : 1 ≤ H) (k : Fin m → ℕ) (hk : ∀ i, k i ≤ r * r + 1) :
    ∃ B ∈ integralCommutant G, B.trace ≠ 0 ∧ centralizer {B} = centralizer {∑ i, (k i : ℂ) • Y i} ∧
      (pairing (form (form Q)) (pack B) (pack B)).re ≤ ((sumBound r * H : ℕ) : ℝ)^2 := by
  let A := ∑ i, (k i : ℂ) • Y i
  let R := order G
  have hA : A ∈ R := by
    apply R.sum_mem
    intro i _
    rw [Nat.cast_smul_eq_nsmul]
    exact R.nsmul_mem (hY i) _
  obtain ⟨f, hf⟩ := length_norm hF
  have hlen (i) : ‖f (Y i)‖ ≤ H := (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
    ((hf _ (hY i)).le.trans (hy i))
  have ha : ‖f A‖ ≤ (J * (r * r + 1) * H : ℕ) := by
    rw [show A = ∑ i, (k i : ℂ) • Y i from rfl, map_sum]
    calc
      _ ≤ ∑ _ : Fin m, ((r * r + 1 : ℕ) : ℝ) * H := norm_sum_le_of_le _ fun i _ => by
        rw [map_smul, norm_smul, Complex.norm_natCast]
        exact mul_le_mul (Nat.cast_le.mpr (hk i)) (hlen i) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = (m * (r * r + 1) * H : ℕ) := by simp [mul_assoc]
      _ ≤ _ := Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm))
  have hh : ‖f A‖ + (r : ℝ) ≤ (sumBound r * H : ℕ) := by
    refine (add_le_add_left ha _).trans ?_
    rw [← Nat.cast_add, Nat.cast_le, sumBound, add_mul, add_mul]
    have : r ≤ r * H := le_mul_of_one_le_right' hH
    omega
  by_cases ht : A.trace = 0
  · have h₁ : ‖f 1‖ ≤ r := by
      have had : Adj (form Q) (1 : Mat (r * r)) := by simp [Adj]
      apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
      rw [hf _ R.one_mem, pairing_eq_dotProduct, adjoint_pack (EndHodge.polarized hF) had, pack_trace,
        one_mul, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, Nat.cast_mul, pow_two]
    have hB := R.add_mem hA R.one_mem
    refine ⟨A + 1, hB, ?_, ?_, ?_⟩
    · rw [trace_add, ht, zero_add]
      simpa using Nat.ne_of_gt (Nat.mul_pos hr hr)
    · change centralizer {A + 1} = centralizer {A}
      ext X
      simp [centralizer, mul_add, add_mul]
    rw [← hf _ hB, map_add]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ((add_le_add_right h₁ _).trans hh)) _
  refine ⟨A, hA, ht, rfl, ?_⟩
  rw [← hf _ hA]
  exact pow_le_pow_left₀ (norm_nonneg _) ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hh) _

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## A quadratic bound for a single line

The positive operator annihilating the grading can have large
coefficients. A minor of its commutator map on negative weights
still has full required rank at a small integral combination of
a basis. Adding the identity if necessary gives nonzero trace.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Set EndHodge GradingProjector
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {F : Mat r} {L M : Submodule ℂ (Mat r)}

private theorem select_operator (hF : Polarized w a Q F) (hr : 0 < r) (hc : GradingLie.Closed L)
    (hg : grade w a F ∈ L) {N : ℕ} (hN : 1 ≤ N)
    {A : Mat (r * r)} (hA : A ∈ Submodule.span ℂ (operators w a Q F N))
    (h₀ : A.mulVec (pack (grade w a F)) = 0)
    (hk : ∀ X, A.mulVec (pack X) = 0 → X ∈ M) :
    ∃ B ∈ operators w a Q F (sumBound r * N), B.trace ≠ 0 ∧
      Filtered.rank (parabolicSpace a F) (L ⊓ centralizer {B}) ≤ Filtered.rank (parabolicSpace a F) (L ⊓ M) := by
  let Y := operators w a Q F N
  have h : grade w a F ∈ centralizer Y := fun _ hy =>
    HodgeCommutant.lie_le (rational_pointGroup w a F hF.basis) (grade_mem_lie w a F hF.basis) _ hy.1
  have ha : grade w a F ∈ centralizer {A} := by
    rintro _ rfl
    exact (Arithmetic.commutes_on_span (EndHodge.ad (grade w a F)) (s := Y) (fun B hb => (h B hb).symm) hA).symm
  have hca : GradingLie.Closed (L ⊓ centralizer {A}) :=
    fun X hx Z hz => ⟨hc X hx.1 Z hz.1, closed_centralizer _ X hx.2 Z hz.2⟩
  have hle := centralizer_rank hF.basis A hca ⟨hg, ha⟩ h₀ hk
  obtain ⟨v, hv, he, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ Y
  have hn : Module.finrank ℂ (Submodule.span ℂ Y) ≤ r * r * (r * r) := by
    simpa [Mat, Module.finrank_matrix] using (Submodule.span ℂ Y).finrank_le
  have hv' : grade w a F ∈ centralizer (range v) := by
    rintro _ ⟨i, rfl⟩
    exact h _ (hv i)
  obtain ⟨k, hk', hs⟩ := exists_integer_combination hF.basis hc hg v hv' (he ▸ hA)
  obtain ⟨B, hB, ht, hc', hn'⟩ := sum_nonzero_trace hF hr v hn (fun i => (hv i).1)
    (fun i => (hv i).2) hN k hk'
  exact ⟨B, ⟨hB, hn'⟩, ht, hc' ▸ hs.trans hle⟩

/-- Assume only that L is closed under Lie brackets and belongs to
the Lie algebra of a group of similitudes. The multiplicative
constant depends on the lattice and its polarization alone. -/
theorem fourth_quadratic (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {w a F}, Polarized w a Q F →
      ∀ {G : Set (Mat r)} (hG : RationalGroup G), G ⊆ similitudeGroup Q →
      ∀ {L : Submodule ℂ (Mat r)}, GradingLie.Closed L → L ≤ lieSpace hG →
      ∀ {H s}, 1 ≤ H → ShortFamily w a Q F L H s →
      ∃ (v : Tensor.Word r 4 1 → ℂ) (hi : Tensor.IntegralVec v) (hn : v ≠ 0),
        (0 < r → OrdinaryFourth v) ∧ hodgeTorus w a F ⊆ PointSeparator.stabilizer v ∧
        (Tensor.pair 4 1 Q v v).re ≤ ((C * H^2 : ℕ) : ℝ)^2 ∧
        Filtered.rank (parabolicSpace a F) (L ⊓ lieSpace (PointSeparator.rational_stabilizer hi hn)) ≤ s := by
  by_cases hz : r = 0
  · subst r
    refine ⟨1, by decide, ?_⟩
    intro w a F _ G hG _ L _ _ H s hH h
    obtain ⟨v, hi, hn, hv, hh⟩ := fourth_zero w a Q F (one_le_pow₀ hH (n := 2))
    refine ⟨v, hi, hn, by simp, hv, by simpa using hh, ?_⟩
    apply (Filtered.rank_mono _ ?_).trans h.2
    exact fun X _ => (Subsingleton.elim 0 X) ▸ (L ⊓ kernel w a (integralForm Q) F H).zero_mem
  obtain ⟨C, hC, hK⟩ := joint_kernel (integralForm Q) (integral_den Q)
  obtain ⟨d, hd, he⟩ := fourth_of_endomorphism Q
  have hs : 0 < sumBound r := by unfold sumBound; omega
  refine ⟨d * sumBound r * C, by positivity, ?_⟩
  rintro w a F hF G hG hQ L hc hL H s hH ⟨hg, hr⟩
  have hp : 0 < (Q.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero Q.den_ne_zero)
  obtain ⟨A, hA, h₀, hk⟩ := hK (polarized_smul hF hp) H
  have hf : form (integralForm Q) = form Q := form_smul hF.nondegenerate hp.ne'
  unfold operators at hA
  rw [hf] at hA
  obtain ⟨Y, ⟨hY, hb⟩, ht, hu⟩ := select_operator hF (Nat.pos_of_ne_zero hz) hc hg
    (one_le_mul hC (one_le_pow₀ hH)) hA h₀ hk
  obtain ⟨v, hi, hn, ho, hv, hl, _, hsub⟩ := he hF Y hY ht
  refine ⟨v, hi, hn, fun _ => ho, hv, ?_, ?_⟩
  · rw [hl, ← Nat.cast_pow, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_
    push_cast
    ring
  apply (Filtered.rank_mono _ ?_).trans (hu.trans hr)
  exact fun X h => ⟨h.1, hsub hG hQ ⟨hL h.1, h.2⟩⟩

end
end ZilberPink.Coordinates.HodgeTensors

/-! A polynomial denominator bound for a witness inside the given Lie algebra. -/

namespace ZilberPink.Coordinates.HodgeTensors
open Set GradingProjector
open private PointSeparator.inf_pair PointSeparator.boundedLie_le from ZilberPink.GlobalCounts.TensorCount
noncomputable section

/-- The exponent depends only on the lattice rank. The constant also depends
on the polarization. The two inputs are the ambient projector denominator
and the tensor length cutoff. -/
theorem witness_in_ambient (r : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ Q : Matrix (Fin r) (Fin r) ℚ, ∃ C : ℕ, 0 < C ∧
      ∀ {w a F}, Polarized w a Q F →
      ∀ {G : Set (Mat r)} (hG : RationalGroup G), G ⊆ similitudeGroup Q →
      ∀ {L : Submodule ℂ (Mat r)} {N H s}, L ≤ lieSpace hG →
        BoundedLie w a Q F L N → 1 ≤ H → ShortFamily w a Q F L H s →
        ∃ T : LieWitness w a Q F (C * (N * H)^e) s, T.L ≤ L := by
  obtain ⟨A, e, hA⟩ := boundedLie_inf r 2
  let t := 9 * (r * r)
  refine ⟨(2 * t + 1) * e + 1, by omega, fun Q => ?_⟩
  obtain ⟨B, hB, hfour⟩ := fourth_quadratic Q
  obtain ⟨D, hD⟩ := Intrinsic.line_denominator_containing Q 4 1
  let J := D * B^t + 1
  refine ⟨A * J^e + 1, by omega, ?_⟩
  intro w a F hF G hG hQ L N H s hL hb hH h
  have hN : 1 ≤ N := by
    obtain ⟨_, d, hd, hn, _⟩ := hb.2.2.2
    exact (Int.natAbs_pos.mpr hd).trans_le hn
  obtain ⟨v, hi, hn, _, ht, hl, hs⟩ := hfour hF hG hQ hb.2.1 hL hH h
  let hS := PointSeparator.rational_stabilizer hi hn
  have hr := GradingLie.rational_lie hS
  have hc := GradingLie.closed_lie hS
  have hg := lieSpace_mono (rational_pointGroup w a F hF.basis) hS (pointGroup_le w a F hS ht)
    (grade_mem_lie w a F hF.basis)
  obtain ⟨P, _⟩ := exists_projector_lie hF hr hc hg
  obtain ⟨d, hd, hi', hd'⟩ := hD hF hS ht (PointSeparator.detector hi hn) rfl rfl
    (B * H^2) (one_le_mul hB (one_le_pow₀ hH)) hl P
  let M := J * (N * H)^(2 * t + 1)
  have hm : N ≤ M := calc
    N ≤ N * H := le_mul_of_one_le_right' hH
    _ ≤ (N * H)^(2 * t + 1) := Nat.le_self_pow (by omega) _
    _ ≤ M := le_mul_of_one_le_left' (by omega)
  have hm' : D * (B * H^2)^t ≤ M := by
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    refine Nat.mul_le_mul (Nat.le_succ _) ?_
    exact (Nat.pow_le_pow_left (le_mul_of_one_le_left' hN) _).trans
      (pow_le_pow_right₀ (one_le_mul hN hH) (Nat.le_succ _))
  have hk := hA hF ![L, lieSpace hS] M (hN.trans hm) (by
    intro i
    fin_cases i
    · exact PointSeparator.boundedLie_le hb hm
    · exact ⟨hr, hc, hg, P, d, hd, hd'.trans hm', hi'⟩)
  rw [PointSeparator.inf_pair, show M = _ from rfl, mul_pow, ← pow_mul, ← mul_assoc] at hk
  obtain ⟨hr', hc', hg', P', b, hb', hb'', hi''⟩ := hk
  refine ⟨⟨L ⊓ lieSpace hS, P', hr', hc', hg', hs, b, hb', hb''.trans ?_, hi''⟩, inf_le_left⟩
  exact Nat.mul_le_mul (Nat.le_succ _) (pow_le_pow_right₀ (one_le_mul hN hH) (Nat.le_succ _))

end
end ZilberPink.Coordinates.HodgeTensors
