import ZilberPink.CollisionLocal

/-! # Ordinary branch frames give continuous tests in all parameters -/

namespace ZilberPink.Coordinates.HodgeMinors.Relative

open Filter Matrix WeightedDisk Plucker
open scoped Topology Matrix.Norms.Elementwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r k : ℕ}
    {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H U F T : E → Mat r} {x : E} {e : Rows r k}

theorem analytic_mul (hT : AnalyticAt ℂ T x) (hF : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (fun t => T t * F t) x := by
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  refine Finset.analyticAt_fun_sum _ fun l _ => ?_
  exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hT i) l).fun_mul
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF l) j)

theorem analytic_wedge (e : Rows r k) (hF : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (fun t => wedge e (F t)) x := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  simp only [wedge,minors,det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul ?_
  refine Finset.analyticAt_fun_prod _ fun j _ => ?_
  exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF (i (σ j))) (e j)

def JointBranch (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H U : E → Mat r) (x : E) : Prop :=
  ∃ K T F : E → Mat r, AnalyticAt ℂ T x ∧ AnalyticAt ℂ F x ∧ ∀ᶠ t in 𝓝 x,
    Polarized w a Q (K t) ∧ (F t).det ≠ 0 ∧ (∀ p, step a (F t) p = step a (K t) p) ∧
    U t * H t = T t * K t ∧ ∀ k (e : Rows r k), value w Q (level a e) (wedge e (H t)) = value w Q (level a e) (wedge e (K t))

theorem JointBranch.presented (h : JointBranch w a Q H U x) (he : Select a p e) :
    Presented (fun t => wedge e (U t * H t)) (fun t => value w Q (level a e) (wedge e (H t))) x := by
  obtain ⟨K,T,F,hT,hF,ht⟩ := h
  let f := fun t => wedge e (T t * F t)
  let D := fun t => value w Q (level a e) (wedge e (F t))
  refine ⟨f,D,analytic_wedge _ (analytic_mul hT hF),
    (continuous_value ..).continuousAt.comp (analytic_wedge _ hF).continuousAt,?_,?_⟩
  · obtain ⟨hK,hd,hf,_⟩ := ht.self_of_nhds
    obtain ⟨c,hc,heq⟩ := he.proportional hK.basis hd (hf p).le
    unfold D
    rw [heq,value_smul]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (he.wedge_pos hK)
  filter_upwards [ht] with t ht
  obtain ⟨c,hc,heq⟩ := he.proportional ht.2.1 ht.1.basis (ht.2.2.1 p).ge
  refine ⟨c,hc,?_,?_⟩
  · simp only [f,ht.2.2.2.1,wedge_mul,heq,mulVec_smul]
  rw [ht.2.2.2.2 k e,heq,value_smul]

end ZilberPink.Coordinates.HodgeMinors.Relative
