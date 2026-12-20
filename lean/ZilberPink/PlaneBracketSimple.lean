import ZilberPink.PlaneBracketBlocks
import ZilberPink.PlaneVariationOperations
import ZilberPink.LogDegreeGauge

/-! A flat bilinear operation has at most a simple pole in normalized logarithmic frames. -/

namespace ZilberPink.Coordinates.PlaneVariation.Operation

open HodgeMinors HodgeMinors.Residue Matrix Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {d : ℕ} {T : Mat d} (J : Operation d) (D : HodgeMinors.Residue.Data T)

theorem transform_prod (A B : Mat d) (v : Vec d) :
    J.transform (A * B) v = A * J.transform B (A⁻¹.mulVec v) * A⁻¹ := by
  simp only [transform,Matrix.mul_inv_rev,mulVec_mulVec,mul_assoc]

def cleared (c t : ℂ) (K : Mat d) (v : Vec d) :=
  ∑ i : Fin D.m, ∑ j : Fin D.m, ∑ k : Fin D.m, (if j.val + k.val = i.val then t else c) •
    (K⁻¹ * J.block D i j k (K.mulVec v) * K)

theorem analytic_cleared {b : ℂ → ℂ} {K : ℂ → Mat d} {z : ℂ} (c : ℂ) (v : Vec d)
    (hb : AnalyticAt ℂ b z) (hk : AnalyticAt ℂ K z) (hn : (K z).det ≠ 0) :
    AnalyticAt ℂ (fun t => J.cleared D c (b t) (K t) v) z := by
  unfold cleared
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    Finset.analyticAt_fun_sum _ fun k _ => ?_
  have ha : AnalyticAt ℂ (fun t => J.block D i j k ((K t).mulVec v)) z := by
    simp_rw [block,mulVec_mulVec]
    exact (analyticAt_const.fun_mul (((J.coefficient v).toContinuousLinearMap.analyticAt _).comp
      ((analyticAt_const (v := projection D.S j)).fun_mul hk))).fun_mul analyticAt_const
  have h : AnalyticAt ℂ (fun t => if j.val + k.val = i.val then b t else c) z := by
    split_ifs
    · exact hb
    exact analyticAt_const
  exact h.fun_smul (((LogDegree.analytic_inverse hk hn).fun_mul ha).fun_mul hk)

theorem clears (h : J.Preserves T) {t c : ℂ} (ht : t ≠ 0) (hc : c ≠ 0)
    {K : Mat d} (hk : K.det ≠ 0) (v : Vec d) :
    t • J.transform (K⁻¹ * phase D.L (logCoord (t/c))) v = J.cleared D c t K v := by
  rw [J.transform_prod,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk),J.phase_blocks D h]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum,Matrix.mul_smul,Matrix.smul_mul,smul_smul,cleared]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : J.block D i j k (K.mulVec v) = 0
  · simp [hz]
  rw [J.weight D h i j k _ hz]
  split_ifs
  · simp
  rw [mul_neg,Complex.exp_neg,mul_comm (logCoord _),exp_turn_logCoord (div_ne_zero ht hc),
    inv_div,mul_div_cancel₀ _ ht]

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {U : RationalChange d}

theorem Flat.puncture (h : J.Flat V) (G : V.LogPuncture p r f x U) : J.Preserves U.l := by
  have hh (z : ℂ) (hz : ‖Complex.exp z‖ ≤ 1) : J.Preserves (G.marking z).l := by
    obtain ⟨γ,hγ⟩ := (G.flat _ (Energy.Hermitian.EndCover.logParameter_mem G.bounds.ramified.pos 1 hz)).1
    change V.transportChange γ = G.marking z at hγ
    rw [← hγ]
    exact h γ
  have hz : ‖Complex.exp (0:ℂ)‖ ≤ 1 := by simp
  have hu : ‖Complex.exp (0+turn)‖ ≤ 1 := by simp [turn]
  have he := G.marking_shift hz
  have ht : U = G.marking 0 * (G.marking (0+turn))⁻¹ := by rw [he,_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left]
  rw [ht,RationalChange.mul_l,RationalChange.inv_l,← Matrix.inv_eq_right_inv (G.marking _).lv]
  exact (hh _ hz).mul ((hh _ hu).inv (G.marking _).det_left_ne_zero)

end
end ZilberPink.Coordinates.PlaneVariation.Operation
