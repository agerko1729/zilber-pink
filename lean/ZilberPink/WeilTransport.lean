import ZilberPink.HodgeMetric
import ZilberPink.IntegralChange
import ZilberPink.MetricCompact
import ZilberPink.TensorTransport

namespace ZilberPink.Coordinates

open Set Matrix Filter
open scoped Topology ComplexOrder

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q R : Matrix (Fin r) (Fin r) ℚ}
  {B D : Mat r} {e : RationalChange r}

/-- Integral changes of marking preserving the pairing and carrying
the filtration of the first frame onto that of the second. -/
def integralFlagTransports (a : Fin r → ℤ) (Q R : Matrix (Fin r) (Fin r) ℚ)
    (B D : Mat r) : Set (RationalChange r) :=
  {e | e.integral ∧ (∀ v u, pairing R (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) ∧
    ∀ p, e.l.mulVec '' step a B p = step a D p}

noncomputable def weilForm (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) : Mat r :=
  (Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I

/-- Conjugation gives the opposite triangularity condition, so a real
map of filtrations respects the pure splitting. -/
theorem intertwine_torusOperator (hB : Polarized w a Q B) (hD : Polarized w a R D)
    {T : Mat r} (hT : T.map (starRingEnd ℂ) = T)
    (hf : ∀ p, T.mulVec '' step a B p = step a D p) (z : ℂ) :
    torusOperator w a D z * T = T * torusOperator w a B z := by
  let L := D⁻¹ * T * B
  have hblock (i j) (h : a i ≠ a j) : L i j = 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact Tensor.transport_zero hD hf h
    · simpa only [hT] using Tensor.conj_transport_zero hB hD hf h
  let S := diagonal (fun j => z ^ a j * (star z) ^ (w - a j))
  have he : S * L = L * S := by
    ext i j
    simp only [S, diagonal_mul, mul_diagonal]
    by_cases h : a i = a j
    · rw [h, mul_comm]
    · rw [hblock i j h, mul_zero, zero_mul]
  change D * S * D⁻¹ * T = T * (B * S * B⁻¹)
  calc
    _ = D * (S * L) * B⁻¹ := by
      simp only [L, mul_assoc, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis), mul_one]
    _ = D * (L * S) * B⁻¹ := by rw [he]
    _ = _ := by
      simp only [L, ← mul_assoc, D.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hD.basis), one_mul]

theorem quadratic_weilForm_transport (hB : Polarized w a Q B) (hD : Polarized w a R D)
    (he : e ∈ integralFlagTransports a Q R B D) (v : Vec r) :
    MetricCompact.quadratic (weilForm w a R D) (e.l.mulVec v) =
      MetricCompact.quadratic (weilForm w a Q B) v := by
  have hT : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat i j
    simp [← hq]
  have hc : star (e.l.mulVec v) = e.l.mulVec (star v) := by
    funext i
    rw [← hT]
    simpa only [hT] using (starRingEnd ℂ).map_mulVec e.l v i
  have hi := intertwine_torusOperator hB hD hT he.2.2 Complex.I
  unfold MetricCompact.quadratic weilForm
  simp only [← mulVec_mulVec, dotProduct_transpose_mulVec, ← pairing_eq_dotProduct]
  rw [hc, mulVec_mulVec, hi, ← mulVec_mulVec, he.2.1]

/-- A uniform finite list of integral isometries for two varying
forms. Only the target form at the center needs to be positive definite. -/
theorem finite_integral_isometries_near {X : Type*} [TopologicalSpace X] {x : X}
    {F H : X → Mat r} (hf : ContinuousAt F x) (hh : ContinuousAt H x) (hp : (H x).PosDef) :
    ∃ K : Finset (RationalChange r), ∀ᶠ y in 𝓝 x, ∀ e : RationalChange r, e.integral →
      (∀ v, MetricCompact.quadratic (H y) (e.l.mulVec v) = MetricCompact.quadratic (F y) v) →
      e ∈ K := by
  classical
  have hc (j : Fin r) : ∃ K : Finset (Vec r), ∀ᶠ y in 𝓝 x, ∀ e : RationalChange r,
      e.integral → MetricCompact.quadratic (H y) (e.l.col j) =
        MetricCompact.quadratic (F y) (Pi.single j 1) → e.l.col j ∈ K := by
    let v : Vec r := Pi.single j 1
    let b := MetricCompact.quadratic (F x) v + 1
    have hq : Continuous (fun M : Mat r => MetricCompact.quadratic M v) :=
      Complex.continuous_re.comp (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    have hlt : ∀ᶠ y in 𝓝 x, MetricCompact.quadratic (F y) v < b :=
      (hq.continuousAt.comp hf).eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨K, _, hk⟩ := MetricCompact.finite_integral_near (S := univ) (A := H)
      (fun j k => (continuousAt_pi.mp (continuousAt_pi.mp hh j) k).continuousWithinAt) hp b
    rw [nhdsWithin_univ] at hk
    refine ⟨K, ?_⟩
    filter_upwards [hk, hlt] with y hy hy' e he heq
    exact hy _ (fun i => he.1 i j) (heq.le.trans hy'.le)
  choose K hK using hc
  have hinj : Function.Injective (fun e : RationalChange r => e.l.col) :=
    fun _ _ h => RationalChange.eq_of_left_eq (Matrix.ext fun i j => congrFun (congrFun h j) i)
  have hfin := (Set.Finite.pi' (fun j => (K j).finite_toSet)).preimage hinj.injOn
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [eventually_all.mpr hK] with y hy e he hq
  refine hfin.mem_toFinset.mpr fun j => hy j e he ?_
  simpa only [Matrix.mulVec_single_one] using hq (Pi.single j 1)

end ZilberPink.Coordinates
