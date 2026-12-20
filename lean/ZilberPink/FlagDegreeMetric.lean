import ZilberPink.PlaneVariationAdapted
import ZilberPink.ACHTestBound

/-!
# Comparing determinant norms in different charts
-/

namespace ZilberPink.Coordinates.FlagDegree

open Matrix Filter HodgeMinors PlaneVariation Plucker PlaneFlag
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {e : Rows r k}
  {Q Q' : Matrix (Fin r) (Fin r) ℚ}

theorem value_isometry (A : RationalChange r)
    (hA : ∀ v u, pairing Q (A.l.mulVec v) (A.l.mulVec u) = pairing Q' v u)
    (e : Rows r k) (L : ℤ) (B : Mat r) :
    HodgeMinors.value w Q L (wedge e (A.l * B)) = HodgeMinors.value w Q' L (wedge e B) := by
  have he : A.l.conjTranspose = A.l.transpose := by
    ext i j
    obtain ⟨q,hq⟩ := A.l_rat j i
    change star (A.l j i) = A.l j i
    simp [← hq]
  have ht : A.l.conjTranspose * formMatrix Q * A.l = formMatrix Q' := by
    rw [he,mul_assoc]
    simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose
      ((pairing_isometry_iff _ _ _).mp hA)
  unfold HodgeMinors.value
  rw [wedge_mul,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,← power_adjoint,← power_mul,← power_mul]
  rw [show (Q.map (algebraMap ℚ ℂ)).transpose = formMatrix Q from rfl,ht]
  rfl

def minor (B : PolMat r) (e s : Rows r k) : Polynomial ℂ := (B.submatrix s e).det

theorem eval_minor (B : PolMat r) (e s : Rows r k) (t : ℂ) :
    (minor B e s).eval t = wedge e (evaluate B t) s := (Polynomial.evalRingHom t).map_det _

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {P : Finset ℂ}
    {f : ℂ → X} {V : Variation M r} {hf : Curve M P f} {F : Global V hf} {B : PolMat r}

structure Matches (F : Global V hf) (B : PolMat r) : Prop where
  basis : ∀ t, (evaluate B t).det ≠ 0
  steps : ∀ t ∉ P, ∀ l, step V.label (evaluate B t) l = step V.label (F.H t) l

def metric (F : Global V hf) (B : PolMat r) (e : Rows r k) (z : ℂ) : ℝ :=
  (HodgeMinors.value V.weight (V.Q (f z)) (level V.label e) (wedge e (F.F z * evaluate B z)))⁻¹

variable (h : Matches F B) (he : Select V.label p e) {z : ℂ}

include h in
theorem Matches.native (hz : z ∉ P) :
    step V.label (F.F z * evaluate B z) p = step V.label (V.H (f z) (f z)) p := by
  have hs (T L : Mat r) : step V.label (T*L) p = T.mulVec '' step V.label L p := columnSpace_mul ..
  rw [hs,h.steps z hz,← hs,Global.H,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (F.basis z))]

include h he in
theorem Matches.positive (hz : z ∉ P) : 0 < metric F B e z := by
  have hb := V.polarized _ _ (V.covers (f z))
  have hd : (F.F z * evaluate B z).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (F.basis z) (h.basis z)
  obtain ⟨c,hc,hu⟩ := he.proportional hb.basis hd (h.native hz).le
  rw [metric,hu,value_smul]
  exact inv_pos.mpr (mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (he.wedge_pos hb))

include h he in
theorem Matches.test (hz : z ∉ P) (s : Rows r k) (A : RationalChange r)
    (hA : ∀ v u, pairing Q (A.l.mulVec v) (A.l.mulVec u) = pairing (V.Q (f z)) v u)
    {H U : ℂ → Mat r} {t : ℂ} (hH : (H t).det ≠ 0)
    (hstep : step V.label (A.l * V.H (f z) (f z)) p = step V.label (H t) p)
    (hU : U t * A.l = (F.F z)⁻¹) :
    ‖(minor B e s).eval z‖^2 * metric F B e z = HodgeMinors.test V.weight V.label Q H U e s s 0 t := by
  let Y := F.F z * evaluate B z
  have hd : (A.l*Y).det ≠ 0 := by
    simp only [Y,det_mul]; exact mul_ne_zero A.det_left_ne_zero (mul_ne_zero (F.basis z) (h.basis z))
  have hs : step V.label (A.l * Y) p = step V.label (H t) p := by
    rw [← hstep]
    have hu (G : Mat r) : step V.label (A.l*G) p = A.l.mulVec '' step V.label G p := columnSpace_mul ..
    rw [hu,hu]
    rw [show step V.label Y p = _ from h.native hz]
  obtain ⟨c,hc,hu⟩ := he.proportional hH hd hs.le
  have ht : wedge e (evaluate B z) = c • wedge e (U t * H t) := by
    have hh : evaluate B z = U t * (A.l * Y) := by
      rw [← mul_assoc,hU]
      exact (nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (F.basis z))).symm
    rw [hh,wedge_mul,hu,mulVec_smul,← wedge_mul]
  rw [eval_minor,metric,← value_isometry A hA,hu,value_smul,ht,HodgeMinors.test]
  simp only [zero_mul,sub_zero,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← div_eq_mul_inv]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))

end
end ZilberPink.Coordinates.FlagDegree
