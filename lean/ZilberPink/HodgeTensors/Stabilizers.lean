import ZilberPink.HodgeTensors.Families
import ZilberPink.TransportAdjointSkew
import ZilberPink.JointDominanceCommutator

/-!
# Comparing the infinitesimal stabilizers of a vector and its line

## Exact vector stabilizers inside the isometries

The isometry subgroup is normal in the similitudes and its Lie
algebra contains the circle grading. Intersecting a Lie subalgebra
containing the grading with the isometry Lie algebra therefore
preserves its image modulo the flag stabilizer.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Set Tensor
open private PointSeparator.Poly PointSeparator.coeff PointSeparator.eval
  PointSeparator.eval_coeff PointSeparator.recover from ZilberPink.PointSeparatorLine
noncomputable section

variable {r m k : ℕ} {v : Word r m k → ℂ} {w : ℤ} {a : Fin r → ℤ}
  {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}

/-- Invertible matrices fixing the tensor itself. -/
def vectorStabilizer (v : Word r m k → ℂ) : Set (Mat r) :=
  {T | T.det ≠ 0 ∧ (rho m k T).mulVec v = v}

theorem rational_vectorStabilizer (hi : IntegralVec v) : RationalGroup (vectorStabilizer v) := by
  refine ⟨?_, ⟨by simp, by simp⟩, ?_, ?_⟩
  · choose b hb using hi
    let p (i : Word r m k) : PointSeparator.Poly r :=
      ∑ j, PointSeparator.coeff i j * (b j : PointSeparator.Poly r) - (b i : PointSeparator.Poly r)
    have he (T : Mat r) (i : Word r m k) :
        PointSeparator.eval T (p i) = 0 ↔ (rho m k T).mulVec v i = v i := by
      simp only [p, map_sub, map_sum, map_mul, PointSeparator.eval_coeff, map_intCast, hb,
        mulVec, dotProduct, sub_eq_zero]
    refine ⟨range p, Set.ext fun T => ?_⟩
    constructor
    · rintro ⟨ht, hv⟩
      exact ⟨ht, fun _ ⟨i, h⟩ => h ▸ (he T i).mpr (congrFun hv i)⟩
    rintro ⟨ht, hp⟩
    exact ⟨ht, funext fun i => (he T i).mp (hp _ (mem_range_self i))⟩
  · rintro T ⟨ht, hv⟩ U ⟨hu, hz⟩
    exact ⟨by rw [det_mul]; exact mul_ne_zero ht hu, by rw [rho_mul, ← mulVec_mulVec, hz, hv]⟩
  rintro T ⟨ht, hv⟩
  have hu := isUnit_iff_ne_zero.mpr ht
  have h := PointSeparator.recover T ht v
  rw [hv] at h
  exact ⟨T⁻¹, ⟨(T.isUnit_nonsing_inv_det hu).ne_zero, h⟩, T.mul_nonsing_inv hu, T.nonsing_inv_mul hu⟩

theorem mem_lie_vectorStabilizer (hi : IntegralVec v) (X : Mat r) :
    X ∈ lieSpace (rational_vectorStabilizer hi) ↔ (QuadraticLie.diff m k X).mulVec v = 0 := by
  let G := rational_vectorStabilizer hi
  constructor
  · intro h
    have he (t : ℝ) := (G.expFlow_mem h t).2
    funext i
    have hd := QuadraticLie.diff_flow X v i
    simp only [he] at hd
    exact hd.unique (hasDerivAt_const _ _)
  intro h
  have ht (t : ℝ) : expFlow X t ∈ vectorStabilizer v := by
    have hh : expFlow X (-t) * expFlow X t = 1 := by rw [← expFlow_add, neg_add_cancel, expFlow_zero]
    refine ⟨det_ne_zero_of_left_inverse hh, ?_⟩
    have he := flow_eigenvector (fun t => rho m k (expFlow X t))
      (by simp only [expFlow_zero, rho_one]) (fun s t => by simp only [expFlow_add, rho_mul]) v 0
      (fun i => by simpa only [h, Pi.zero_apply, zero_mul] using QuadraticLie.diff_flow X v i) t
    simpa only [mul_zero, Complex.exp_zero, one_smul] using he
  have hh := G.real_deriv_mem_lie (expFlow_zero X) (Filter.Eventually.of_forall ht) (expFlow_analytic X)
  rwa [show (fun i j => deriv (fun t => expFlow X t i j) 0) = X from
    Matrix.ext fun i j => (expFlow_deriv X i j).deriv] at hh

local notation "q" => Q.map (algebraMap ℚ ℂ)
local notation "I" => lieSpace (rational_formIsometries Q)

private theorem grade_isometry (hF : Polarized w a Q F) : grade w a F ∈ I := by
  have hm (t : ℝ) : torusFlow w a F Complex.I t ∈ formIsometries Q := by
    let z := Complex.exp ((t : ℂ) * Complex.I)
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    have hc : star z = z⁻¹ := by simp [z, ← Complex.exp_conj, Complex.exp_neg]
    refine ⟨torus_invertible w a F hF.basis (torusOperator_mem _ _ _ hF.basis hz), ?_⟩
    change (torusOperator w a F z).transpose * q * torusOperator w a F z = q
    rw [hF.torusOperator_pull hz, ← mul_zpow, hc, mul_inv_cancel₀ hz, _root_.one_zpow, one_smul]
  have h := (rational_formIsometries Q).real_deriv_mem_lie (torusFlow_zero w a F hF.basis Complex.I)
    (Filter.Eventually.of_forall hm) (torusFlow_analyticAt w a F Complex.I 0)
  rw [torusFlow_deriv_I] at h
  simpa only [smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul] using (I).smul_mem Complex.I⁻¹ h

private theorem normalizes_isometries : similitudeGroup Q ⊆ normalizer I := by
  rintro T ⟨ht, c, _, hc⟩
  have hu := isUnit_iff_ne_zero.mpr ht
  have hm : MapsTo (sandwich T T⁻¹) (formIsometries Q) (formIsometries Q) := by
    rintro A ⟨ha, he⟩
    change (T * A * T⁻¹).det ≠ 0 ∧ (T * A * T⁻¹).transpose * q * (T * A * T⁻¹) = q
    refine ⟨by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero ht ha) (T.isUnit_nonsing_inv_det hu).ne_zero, ?_⟩
    calc
      _ = T⁻¹.transpose * (A.transpose * (T.transpose * q * T) * A) * T⁻¹ := by simp only [transpose_mul, mul_assoc]
      _ = T⁻¹.transpose * (T.transpose * q * T) * T⁻¹ := by rw [hc, Matrix.mul_smul, Matrix.smul_mul, he]
      _ = (T * T⁻¹).transpose * q * (T * T⁻¹) := by simp only [transpose_mul, mul_assoc]
      _ = q := by rw [mul_nonsing_inv _ hu, transpose_one, one_mul, mul_one]
  have he : T * 1 * T⁻¹ = 1 := by rw [mul_one, mul_nonsing_inv _ hu]
  exact ⟨ht, fun _ hx => sandwich_lie_of_mapsTo hm he hx⟩

variable {G : Set (Mat r)} {L : Submodule ℂ (Mat r)} {H : ℕ} {s : ℤ}
local notation "P" => parabolicSpace a F

/-- The flag rank is unchanged on restricting to infinitesimal isometries. -/
theorem rank_inter_isometries (hF : Polarized w a Q F) (hc : GradingLie.Closed L)
    (hg : grade w a F ∈ L) (hL : L ≤ lieSpace (rational_similitudeGroup Q)) :
    Filtered.rank P L = Filtered.rank P (L ⊓ I) := by
  have hn := lieSpace_mono (rational_similitudeGroup Q)
    (rational_normalizer (GradingLie.rational_lie (rational_formIsometries Q))) normalizes_isometries
  have h : ∀ X ∈ L, ∀ Y ∈ L ⊓ I, X * Y-Y * X ∈ L ⊓ I :=
    fun X hx Y hy => ⟨hc X hx Y hy.1, lie_normalizer_iff.mp (hn (hL hx)) Y hy.2⟩
  exact le_antisymm (GradeProjection.rank_le_of_normalizes hF.basis ⟨hg, grade_isometry hF⟩
    (fun X hx => h X hx.1) h) (Filtered.rank_mono _ inf_le_left)

open scoped ComplexOrder in
/-- An isometry preserving a nonzero balanced integral tensor line
acts on it by a sign. The Lie algebra fixes the vector. -/
theorem isometry_vector_eq_line (hF : Polarized w a Q F) (hi : IntegralVec v) (hn : v ≠ 0)
    (hb : Balanced w a F v) : I ⊓ lieSpace (rational_vectorStabilizer hi) =
      I ⊓ lieSpace (PointSeparator.rational_stabilizer hi hn) := by
  let S := PointSeparator.rational_stabilizer hi hn
  refine le_antisymm (inf_le_inf_left _ (lieSpace_mono (rational_vectorStabilizer hi) S
    (fun _ h => ⟨h.1, 1, one_ne_zero, by rw [one_smul, h.2]⟩))) ?_
  intro X hx
  refine ⟨hx.1, (mem_lie_vectorStabilizer hi X).mpr ?_⟩
  have he (t : ℝ) : (rho m k (expFlow X t)).mulVec v = v := by
    let A := expFlow X (t/2)
    have hA := ((rational_formIsometries Q).expFlow_mem hx.1 (t/2)).2
    obtain ⟨_, c, _, hc⟩ := S.expFlow_mem hx.2 (t/2)
    have hp := pair_isometry m k ((pairing_isometry_iff Q Q A).mpr hA) v v
    have hd : c * c = 1 := by
      apply mul_right_cancel₀ (pair_pos hF hi hn hb).ne'
      rw [hc] at hp
      simpa only [Tensor.pair, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_assoc,
        one_mul] using hp
    rw [show t = t/2 + t/2 by ring, expFlow_add, rho_mul, ← mulVec_mulVec, hc, mulVec_smul, hc,
      smul_smul, hd, one_smul]
  funext i
  have ht := QuadraticLie.diff_flow X v i
  simp only [he] at ht
  exact ht.unique (hasDerivAt_const _ _)

private theorem kernel_closed : GradingLie.Closed (kernel w a Q F H) := by
  intro X hx Y hy m k v hi hb hh
  exact (mem_lie_vectorStabilizer hi _).mp (GradingLie.closed_lie _
    X ((mem_lie_vectorStabilizer hi X).mpr (hx m k v hi hb hh))
    Y ((mem_lie_vectorStabilizer hi Y).mpr (hy m k v hi hb hh)))

variable (hF : Polarized w a Q F) (hG : RationalGroup G) (hQ : G ⊆ similitudeGroup Q)
local notation "J" => lieSpace (hG.inter (rational_formIsometries Q))

include hF hQ in
/-- The exact vector stabilizer inside the isometries has the same
filtered rank as the line stabilizer in the ambient group. -/
theorem rank_vector_eq_line (hg : grade w a F ∈ lieSpace hG) (hi : IntegralVec v) (hn : v ≠ 0)
    (hb : Balanced w a F v) :
    Filtered.rank P (J ⊓ lieSpace (rational_vectorStabilizer hi)) =
      Filtered.rank P (lieSpace hG ⊓ lieSpace (PointSeparator.rational_stabilizer hi hn)) := by
  let S := PointSeparator.rational_stabilizer hi hn
  have hv := (mem_lie_vectorStabilizer hi _).mpr (QuadraticLie.diff_grade_zero hF.basis hb)
  have h : grade w a F ∈ I ⊓ lieSpace S := (isometry_vector_eq_line hF hi hn hb) ▸ ⟨grade_isometry hF, hv⟩
  have hc : GradingLie.Closed (lieSpace hG ⊓ lieSpace S) := fun X hx Y hy =>
    ⟨GradingLie.closed_lie hG X hx.1 Y hy.1, GradingLie.closed_lie S X hx.2 Y hy.2⟩
  rw [hG.lieSpace_inter (rational_formIsometries Q), inf_assoc, isometry_vector_eq_line hF hi hn hb,
    ← inf_assoc, inf_right_comm]
  exact (rank_inter_isometries hF hc ⟨hg, h.2⟩ (inf_le_left.trans (lieSpace_mono _ _ hQ))).symm

include hF hQ in
/-- For all the short tensors at once, the two ambient groups give the
same rank test with no change of cutoff. -/
theorem shortFamily_iff_isometries :
    ShortFamily w a Q F (lieSpace hG) H s ↔ ShortFamily w a Q F J H s := by
  rw [RationalGroup.lieSpace_inter]
  constructor
  · rintro ⟨hg, hr⟩
    exact ⟨⟨hg, grade_isometry hF⟩, (Filtered.rank_mono _ (inf_le_inf_right _ inf_le_left)).trans hr⟩
  rintro ⟨hg, hr⟩
  let K := kernel w a (integralForm Q) F H
  have hc : GradingLie.Closed (lieSpace hG ⊓ K) := fun X hx Y hy =>
    ⟨GradingLie.closed_lie hG X hx.1 Y hy.1, kernel_closed X hx.2 Y hy.2⟩
  refine ⟨hg.1, ?_⟩
  rw [rank_inter_isometries hF hc ⟨hg.1, grade_mem_kernel hF.basis⟩
    (inf_le_left.trans (lieSpace_mono _ _ hQ)), inf_right_comm]
  exact hr

include hF hQ in
/-- A single short balanced integral vector may be tested inside the
isometries of the ambient rational group. -/
theorem shortFamily_of_vector (hg : grade w a F ∈ lieSpace hG) (hi : IntegralVec v)
    (hb : Balanced w a F v) (hh : (Tensor.pair m k (integralForm Q) v v).re ≤ (H : ℝ)^2)
    (hr : Filtered.rank P (J ⊓ lieSpace (rational_vectorStabilizer hi)) ≤ s) :
    ShortFamily w a Q F (lieSpace hG) H s := by
  apply (shortFamily_iff_isometries hF hG hQ).mpr
  have ht : kernel w a (integralForm Q) F H ≤ lieSpace (rational_vectorStabilizer hi) :=
    fun X hx => (mem_lie_vectorStabilizer hi X).mpr (hx m k v hi hb hh)
  exact ⟨by rw [hG.lieSpace_inter (rational_formIsometries Q)]; exact ⟨hg, grade_isometry hF⟩,
    (Filtered.rank_mono _ (inf_le_inf_left _ ht)).trans hr⟩

include hF hQ in
/-- The tensors in the chosen family may all have different formats. -/
theorem shortFamily_of_vectors {ι : Type*} {m k : ι → ℕ} {u : (i : ι) → Word r (m i) (k i) → ℂ}
    (hg : grade w a F ∈ lieSpace hG) (hi : ∀ i, IntegralVec (u i)) (hb : ∀ i, Balanced w a F (u i))
    (hh : ∀ i, (Tensor.pair (m i) (k i) (integralForm Q) (u i) (u i)).re ≤ (H : ℝ)^2)
    (hr : Filtered.rank P (J ⊓ ⨅ i, lieSpace (rational_vectorStabilizer (hi i))) ≤ s) :
    ShortFamily w a Q F (lieSpace hG) H s := by
  apply (shortFamily_iff_isometries hF hG hQ).mpr
  have ht : kernel w a (integralForm Q) F H ≤ ⨅ i, lieSpace (rational_vectorStabilizer (hi i)) :=
    le_iInf fun i X hx => (mem_lie_vectorStabilizer (hi i) X).mpr (hx _ _ _ (hi i) (hb i) (hh i))
  exact ⟨by rw [hG.lieSpace_inter (rational_formIsometries Q)]; exact ⟨hg, grade_isometry hF⟩,
    (Filtered.rank_mono _ (inf_le_inf_left _ ht)).trans hr⟩

variable {B : ModelObj} (V : Variation B.M r) (z : B.X) {x : B.X} {Z : Subvariety B.X}
local notation "U" => V.rational_genericGroup B.smooth z

/-- A generic marking and one tensor give the member test used in
the degree bounds. The rank on the left uses the exact stabilizer
in the generic isometry subgroup. -/
theorem shortMember_of_vector (hx : V.GenericByPaths Z x) (γ : Path (B.M.point x) (B.M.point z))
    (hi : IntegralVec v) (hb : Balanced V.weight V.label (V.transportedFrame γ).val v)
    (hh : (Tensor.pair m k (integralForm (V.Q z)) v v).re ≤ (H : ℝ)^2)
    (hr : Filtered.rank (parabolicSpace V.label (V.transportedFrame γ).val)
      (lieSpace (((U).inter (rational_formIsometries (V.Q z))).inter (rational_vectorStabilizer hi))) ≤ s) :
    ShortMember V z (lieSpace U) H Z s := by
  obtain ⟨hx, hm⟩ := (V.genericByPaths_iff_smooth B.smooth).mp hx
  have hf := V.polarized_transportedFrame γ
  have hg := pointGroup_le _ _ _ (U) (V.torus_transportedFrame γ)
  have ht := lieSpace_mono (rational_pointGroup _ _ _ hf.basis) (U) hg (grade_mem_lie _ _ _ hf.basis)
  rw [((U).inter (rational_formIsometries (V.Q z))).lieSpace_inter (rational_vectorStabilizer hi)] at hr
  exact ⟨x, hx, hm, γ, shortFamily_of_vector hf (U) (V.genericGroup_le_similitudeGroup B.smooth z)
    ht hi hb hh hr⟩

end
end ZilberPink.Coordinates.HodgeTensors
