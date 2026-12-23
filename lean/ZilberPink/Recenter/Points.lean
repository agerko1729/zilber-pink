import ZilberPink.BKUTorusGrade
import ZilberPink.SpinPointRotation
import ZilberPink.SpinDimensionDefs
import ZilberPink.PermutedSpinJoint
import ZilberPink.BKUSupportRank

/-!
# Symmetries of a ternary Hodge structure
-/

/-!
## Normalizing the point Lie algebra of a polarized ternary fiber

At orbit rank zero one rational rotation detects commutation with the
entire Lie algebra. At rank one any similitude of the polarization
normalizes the point Lie algebra.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Matrix Fuchsian.SpinSquare Set Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

local notation "ι" => algebraMap ℚ ℂ

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B M : Mat 3}

private theorem commute_reverse {R : RationalChange 3} (h : Commute M R.l) : Commute M R.v := by
  change M * R.v = R.v * M
  calc
    _ = R.v * (R.l * M) * R.v := by rw [← mul_assoc, R.vl, one_mul]
    _ = _ := by rw [← h.eq, mul_assoc, mul_assoc, R.lv, mul_one]

private theorem skew_difference {R : RationalChange 3} (h : Isom Q R) :
    R.l - R.v ∈ Joint.skew (Q.map ι) := by
  have he : R.l.transpose * Q.map ι * R.l = Q.map ι := (pairing_isometry_iff _ _ _).mp h
  have hl : R.l.transpose * Q.map ι = Q.map ι * R.v := by
    conv_rhs => rw [← he]
    rw [mul_assoc, R.lv, mul_one]
  have hv : R.v.transpose * Q.map ι = Q.map ι * R.l := by
    conv_lhs => rw [← he]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, R.lv, transpose_one, one_mul]
  change (R.l-R.v).transpose * Q.map ι = -(Q.map ι * (R.l-R.v))
  rw [transpose_sub, sub_mul, mul_sub, hl, hv, neg_sub]

theorem rank_zero_grade_multiple (h : Polarized 0 a Q B) (hs : Shape a) (hr : Joint.rank h = 0)
    {X : Mat 3} (hx : X ∈ Joint.L h) : ∃ t : ℂ, X = t • grade 0 a B := by
  apply Rotation.skew_grade_multiple h hs (Joint.lie_skew h hx)
  exact sub_eq_zero.mpr (h.commute_grade_of_rank_zero hr hx).eq

/-- The skew part of a sufficiently small rational rotation is a
nonzero multiple of the grading. -/
theorem rotation_witness (h : Polarized 0 a Q B) (hs : Shape a) (hr : Joint.rank h = 0) :
    ∃ R : RationalChange 3, Cross.Similarity Q Q R ∧ R.l.mulVec '' piece a B 1 = piece a B 1 ∧
      R.l.trace ≠ 0 ∧ ∀ M : Mat 3, Commute M R.l → Commute M (grade 0 a B) := by
  obtain ⟨v, hv, hn⟩ := Joint.exists_high h hs
  have hl : ∀ᶠ T : Mat 3 in 𝓝 1, T.trace ≠ 0 ∧ (T + 1).det ≠ 0 := by
    apply Filter.Eventually.and
    · exact continuous_id.matrix_trace.continuousAt.eventually_ne (by simp)
    · apply (continuous_id.add continuous_const).matrix_det.continuousAt.eventually_ne
      change ((1 : Mat 3) + 1).det ≠ 0
      rw [← two_smul ℂ (1 : Mat 3), det_smul]
      simp
  obtain ⟨R, hR, ⟨ht, hd⟩, c, hc, hu⟩ := exists_point_rotation h hs hr hn hv hl
  have hsim : Cross.Similarity Q Q R := ⟨1, one_ne_zero, fun x y => by rw [hR x y, one_mul]⟩
  have he : WeightZeroMap R.l a B a B := by
    have hp : R.l.mulVec v ∈ piece a B 1 := hc.symm ▸ FiniteMonodromy.columns_smul hv c
    intro z _
    conv_rhs => rw [← hsim.torus h h hs hs hn hv hp, RationalChange.act, mul_assoc, R.vl, mul_one]
  have hcomp : (MTQuotient.ofChange R).Compatible 0 a B a B := he
  have hg : Commute (grade 0 a B) R.l := by
    have hh : R.l * grade 0 a B * R.v = grade 0 a B := hcomp.l_grade
    change grade 0 a B * R.l = R.l * grade 0 a B
    conv_lhs => rw [← hh]
    rw [mul_assoc, R.vl, mul_one]
  have hne : R.l ≠ 1 := by
    intro h₀
    rw [h₀, one_mulVec] at hc
    have hc' : c = 1 := smul_left_injective ℂ hn (hc.symm.trans (one_smul ℂ v).symm)
    have hb : Module.finrank ℂ (Vec 3) ≤ 1 := by
      apply finrank_le_one_iff.mpr
      refine ⟨v, fun w => ?_⟩
      obtain ⟨u, he⟩ := hu w (by rw [h₀, hc', one_mulVec, one_smul])
      exact ⟨u, he.symm⟩
    simp at hb
  have hnon : R.l - R.v ≠ 0 := by
    intro h₀
    apply hne
    have hh : R.l * R.l = 1 := by nth_rw 2 [sub_eq_zero.mp h₀]; exact R.lv
    apply ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)).mul_left_cancel
    rw [add_mul, hh, one_mul, mul_one, add_comm]
  have hbr : GradeProjection.bracket (grade 0 a B) (R.l - R.v) = 0 :=
    sub_eq_zero.mpr (hg.sub_right (commute_reverse hg)).eq
  obtain ⟨b, hb⟩ := Rotation.skew_grade_multiple h hs (skew_difference hR) hbr
  have hb₀ : b ≠ 0 := fun h₀ => hnon (by rw [hb, h₀, zero_smul])
  refine ⟨R, hsim, he.piece_image R.det_left_ne_zero h.basis h.basis 1, ht, ?_⟩
  intro M hl
  have heq := (hl.sub_right (commute_reverse hl)).eq
  rw [hb, mul_smul_comm, smul_mul_assoc] at heq
  exact smul_right_injective _ hb₀ heq

theorem normalizes_skew {Q : Square 3 ℚ} {T : Mat 3} (h : T ∈ similitudeGroup Q) :
    T ∈ normalizer (Joint.skew (Q.map ι)) := by
  obtain ⟨ht, b, _, he⟩ := h
  have hu := isUnit_iff_ne_zero.mpr ht
  have hu' : IsUnit T.transpose.det := by rwa [det_transpose]
  refine ⟨ht, fun X hx => ?_⟩
  let M := Q.map ι
  let Y := T * X * T⁻¹
  change X.transpose * M = -(M*X) at hx
  change T.transpose * M * T = b • M at he
  change Y.transpose * M = -(M*Y)
  have hy : Y * T = T * X := by simp only [Y, mul_assoc, nonsing_inv_mul _ hu, mul_one]
  have hy' : T.transpose * Y.transpose = X.transpose * T.transpose := by
    rw [← transpose_mul, hy, transpose_mul]
  apply ((isUnit_iff_isUnit_det _).mpr hu').mul_left_cancel
  apply ((isUnit_iff_isUnit_det _).mpr hu).mul_right_cancel
  calc
    T.transpose * (Y.transpose * M) * T = X.transpose * (T.transpose * M * T) := by
      rw [← mul_assoc T.transpose, hy']; simp only [mul_assoc]
    _ = -((T.transpose * M * T) * X) := by rw [he, mul_smul_comm, hx, smul_neg, smul_mul_assoc]
    _ = T.transpose * -(M*Y) * T := by simp only [mul_neg, neg_mul, mul_assoc, hy]

theorem normalizes_rank_one (h : Polarized 0 a Q B) (hr : Joint.rank h = 1)
    (hm : M ∈ similitudeGroup Q) : M ∈ normalizer (Joint.L h) := by
  have hd := Joint.rank_one_dimension h hr
  have hf : Joint.L h = Joint.skew (Q.map ι) :=
    Submodule.eq_of_le_of_finrank_le (Joint.lie_skew h) ((Joint.skew_bound h).trans_eq hd.symm)
  rw [hf]
  exact normalizes_skew hm

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Rational correspondences under change of center

In orbit rank one, two rational matches between the same pair of
highest lines agree up to scalar. In rank zero the highest line is
algebraic. Preserving that line fixes the sign of the action on the
point Lie algebra.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Matrix Fuchsian.SpinSquare Dimension Set
noncomputable section

local notation "ι" => algebraMap ℚ ℂ
variable {M N : Mat 3} {R S : RationalChange 3}

private theorem match_weight (F G : Frame) (he : Cross.Similarity F.Q G.Q R)
    (hp : R.l.mulVec '' piece F.label F.H 1 = piece G.label G.H 1) :
    WeightZeroMap R.l F.label F.H G.label G.H := by
  obtain ⟨v, hv, hn⟩ := Joint.exists_high F.polarized F.shape
  intro z _
  rw [← he.torus F.polarized G.polarized F.shape G.shape hn hv (hp ▸ mem_image_of_mem _ hv),
    RationalChange.act, mul_assoc, R.vl, mul_one]

private theorem match_commutes (F : Frame) (he : WeightZeroMap R.l F.label F.H F.label F.H)
    {X : Mat 3} (hx : X ∈ Joint.L F.polarized) : Commute R.l X := by
  have hrat (σ : ℂ ≃+* ℂ) : R.l.map σ = R.l := (MTQuotient.ofChange R).rational_q σ
  exact Fuchsian.CurveSymmetry.commute_lie
    (fun _ ht => (Permuted.commute_point F.polarized.basis hrat he ht).symm) hx

theorem point_normalizes (F : Frame) (hr : F.rank = 1) (hm : M ∈ similitudeGroup F.Q) :
    M ∈ normalizer (Joint.L F.polarized) := normalizes_rank_one F.polarized hr hm

theorem rank_zero_high (F : Frame) (hr : F.rank = 0) (σ : ArithmeticAut)
    {v : Vec 3} (hv : v ∈ piece F.label F.H 1) : σ ∘ v ∈ piece F.label F.H 1 := by
  rw [Joint.piece_iff_eigen F.polarized.basis] at hv ⊢
  have hG : (grade 0 F.label F.H).map σ = grade 0 F.label F.H :=
    Matrix.ext fun i j => σ.fix (F.polarized.algebraic_grade_of_rank_zero hr i j)
  ext i
  have hh := σ.toRingHom.map_mulVec (grade 0 F.label F.H) v i
  change σ ((grade 0 F.label F.H).mulVec v i) = ((grade 0 F.label F.H).map σ).mulVec (σ ∘ v) i at hh
  rw [hG, hv] at hh
  simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_intCast] using hh.symm

private theorem scalar_nonzero (hn : N.det ≠ 0) {c : ℂ} (he : N * S.l = c • (R.l * M)) :
    c ≠ 0 := by
  intro hc
  have hh := congrArg Matrix.det he
  rw [hc, zero_smul, show (0 : Mat 3).det = 0 from det_eq_zero_of_row_eq_zero 0 (fun _ => rfl), det_mul] at hh
  exact mul_ne_zero hn S.det_left_ne_zero hh

/-- The return rotation need not be the original rotation. The common
highest line at the two centers rules out reversal of the grading. -/
theorem point_centralizes (F : Frame) (hr : F.rank = 0) (σ : ArithmeticAut)
    (hm : M ∈ similitudeGroup F.Q)
    (hv : ∃ v ∈ piece F.label F.H 1, v ≠ 0 ∧ ∃ u ∈ piece F.label F.H 1, M.mulVec v = σ ∘ u)
    (he : ∀ R : RationalChange 3, Cross.Similarity F.Q F.Q R →
      R.l.mulVec '' piece F.label F.H 1 = piece F.label F.H 1 →
      ∃ S : RationalChange 3, Cross.Similarity F.Q F.Q S ∧
        S.l.mulVec '' piece F.label F.H 1 = piece F.label F.H 1 ∧ ∃ c : ℂ, M * S.l = c • (R.l * M)) :
    ∀ X ∈ Joint.L F.polarized, Commute M X := by
  obtain ⟨R, hR, hp, _, hg⟩ := rotation_witness F.polarized F.shape hr
  obtain ⟨S, hS, hq, c, hc⟩ := he R hR hp
  let G := grade 0 F.label F.H
  have hG : G ∈ Joint.L F.polarized := grade_mem_lie 0 _ _ F.polarized.basis
  have hSG := match_commutes F (match_weight F F hS hq) hG
  let Y := M * G * M⁻¹
  have hu := isUnit_iff_ne_zero.mpr hm.1
  have hY : Y * M = M * G := by simp only [Y, mul_assoc, nonsing_inv_mul _ hu, mul_one]
  have hYR : Commute Y R.l := by
    change Y * R.l = R.l * Y
    apply ((isUnit_iff_isUnit_det _).mpr hu).mul_right_cancel
    apply smul_right_injective _ (scalar_nonzero hm.1 hc)
    calc
      c • (Y * R.l * M) = Y * (M * S.l) := by rw [hc, mul_smul_comm, mul_assoc]
      _ = M * S.l * G := by rw [← mul_assoc, hY, mul_assoc, ← hSG.eq, mul_assoc]
      _ = c • (R.l * Y * M) := by rw [hc, smul_mul_assoc, mul_assoc, mul_assoc, hY]
  obtain ⟨b, hb⟩ := Rotation.skew_grade_multiple F.polarized F.shape
    ((normalizes_skew hm).2 G (Joint.lie_skew F.polarized hG))
    (sub_eq_zero.mpr (hg Y hYR).symm.eq)
  change Y = b • G at hb
  obtain ⟨v, hv, hn, u, hw, he⟩ := hv
  have hw' := he.symm ▸ rank_zero_high F hr σ hw
  have hne : M.mulVec v ≠ 0 := fun e => hn
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hu) (e.trans (mulVec_zero _).symm))
  have heig {w : Vec 3} (hw : w ∈ piece F.label F.H 1) : G.mulVec w = (2:ℂ) • w := by
    simpa only [mul_one, sub_zero, Int.cast_ofNat] using grade_piece 0 F.polarized.basis hw
  have hscale : (b * 2) • M.mulVec v = (2:ℂ) • M.mulVec v := by
    rw [mul_smul, ← heig hw', ← smul_mulVec, ← hb, mulVec_mulVec, hY, ← mulVec_mulVec, heig hv, mulVec_smul, heig hw']
  have heq : b = 1 := by
    have hh := smul_left_injective ℂ hne hscale
    linear_combination hh / 2
  rw [hb, heq, one_smul] at hY
  intro X hx
  obtain ⟨t, rfl⟩ := rank_zero_grade_multiple F.polarized F.shape hr hx
  exact (show Commute M G from hY.symm).smul_right t

/-- At rank one the centralizer of the point Lie algebra in the
similitude group consists of scalars. Use the volume form to identify
skew operators with vectors. -/
private theorem scalar_self (F : Frame) (hr : F.rank = 1)
    (he : Cross.Similarity F.Q F.Q R) (hp : WeightZeroMap R.l F.label F.H F.label F.H) :
    ∃ c : ℂ, c ≠ 0 ∧ R.l = c • 1 := by
  obtain ⟨b, hb, h⟩ := he
  let Q := F.Q.map ι
  have he : R.l.transpose * Q * R.l = b • Q := by
    have he (u v : Vec 3) : dotProduct u ((R.l.transpose * Q * R.l).mulVec v) =
        dotProduct u ((b • Q).mulVec v) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm,
        smul_mulVec, dotProduct_smul, smul_eq_mul]
      simpa only [pairing_eq_dotProduct] using h u v
    ext i j
    simpa only [mulVec_single_one, single_one_dotProduct, col_apply] using he (Pi.single i 1) (Pi.single j 1)
  have hform (v : Vec 3) : Q * Joint.op F.Q v = Joint.hat v := Joint.form_op F.polarized.form_unit v
  have hv (v : Vec 3) : b • Joint.hat (R.l.mulVec v) = R.l.det • Joint.hat v := by
    let u := R.l.mulVec v
    have hc := match_commutes F hp (Joint.op_mem F.polarized hr u)
    calc
      b • Joint.hat u = (R.l.transpose * Q * R.l) * Joint.op F.Q u := by
        rw [he, smul_mul_assoc, hform]
      _ = R.l.transpose * Joint.hat u * R.l := by
        rw [mul_assoc, hc.eq, ← mul_assoc, mul_assoc R.l.transpose, hform]
      _ = _ := Joint.hat_congruence R.l v
  refine ⟨R.l.det / b, div_ne_zero R.det_left_ne_zero hb, Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  rw [smul_mulVec, one_mulVec]
  apply Joint.hat_injective
  apply smul_right_injective _ hb
  dsimp only
  rw [hv, map_smul, smul_smul, mul_div_cancel₀ _ hb]

/-- Rational similarities matching rank-one Hodge structures differ
only by a scalar. -/
theorem point_match_unique (F G : Frame) (hr : F.rank = 1)
    (hR : Cross.Similarity F.Q G.Q R) (hp : R.l.mulVec '' piece F.label F.H 1 = piece G.label G.H 1)
    (hS : Cross.Similarity F.Q G.Q S) (hq : S.l.mulVec '' piece F.label F.H 1 = piece G.label G.H 1) :
    ∃ c : ℂ, c ≠ 0 ∧ S.l = c • R.l := by
  let T := R.reverse * S
  have hT : Cross.Similarity F.Q F.Q T := by
    obtain ⟨a, ha, he⟩ := hR.reverse
    obtain ⟨b, hb, hf⟩ := hS
    refine ⟨a*b, mul_ne_zero ha hb, fun x y => ?_⟩
    change pairing F.Q ((R.reverse.l * S.l).mulVec x) ((R.reverse.l * S.l).mulVec y) = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, he, hf, mul_assoc]
  have hW : WeightZeroMap T.l F.label F.H F.label F.H := by
    have hh := match_weight F G hR hp
    have hk := match_weight F G hS hq
    intro z hz
    apply ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr R.det_left_ne_zero)).mul_left_cancel
    change R.l * ((R.v * S.l) * _) = R.l * (_ * (R.v * S.l))
    simp only [← mul_assoc, R.lv, one_mul, hh z hz, hk z hz]
    simp only [mul_assoc, R.lv, mul_one]
  obtain ⟨c, hc, he⟩ := scalar_self F hr hT hW
  refine ⟨c, hc, ?_⟩
  calc
    _ = R.l * T.l := by change S.l = R.l * (R.v * S.l); rw [← mul_assoc, R.lv, one_mul]
    _ = _ := by rw [he, mul_smul_comm, mul_one]

theorem point_match (F G : Frame) (hr : F.rank = 1) (hn : N.det ≠ 0)
    (hR : Cross.Similarity F.Q G.Q R) (hp : R.l.mulVec '' piece F.label F.H 1 = piece G.label G.H 1)
    (he : ∃ S : RationalChange 3, Cross.Similarity F.Q G.Q S ∧
      S.l.mulVec '' piece F.label F.H 1 = piece G.label G.H 1 ∧ ∃ c : ℂ, N * S.l = c • (R.l * M)) :
    ∃ c : ℂ, c ≠ 0 ∧ N * R.l = c • (R.l * M) := by
  obtain ⟨S, hS, hq, c, hc⟩ := he
  obtain ⟨t, ht, h⟩ := point_match_unique F G hr hR hp hS hq
  refine ⟨t⁻¹*c, mul_ne_zero (inv_ne_zero ht) (scalar_nonzero hn hc), ?_⟩
  rw [mul_smul, ← hc, h, mul_smul_comm, inv_smul_smul₀ ht]

end
end ZilberPink.Coordinates.FlagJets.Recenter
