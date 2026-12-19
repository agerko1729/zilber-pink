import ZilberPink.CuspEquationsOffset

/-! # Holomorphic Hodge equations and their offset derivative -/

namespace ZilberPink.Coordinates.JointCusp

open WeightEstimate NormedSpace Matrix HodgeMinors Filter
open scoped Topology

noncomputable section

variable {k d r : ℕ} {N : Fin k → Mat r} {a : Fin r → ℤ} {p : ℤ}

open scoped Matrix.Norms.Frobenius in
private theorem phase_vec (X : Mat r) (v : Vec r) :
    HasDerivAt (fun t => (phase X t).mulVec v) (X.mulVec v) 0 := by
  let P : Mat r →ₗ[ℂ] Vec r :=
    { toFun := fun X => X.mulVec v
      map_add' := fun A B => add_mulVec ..
      map_smul' := fun c A => smul_mulVec .. }
  have h : HasDerivAt (phase X) X (0:ℂ) := by
    simpa only [phase,zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const X (0:ℂ)
  exact P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

open scoped Matrix.Norms.Elementwise

def residual (a : Fin r → ℤ) (p : ℤ) (N : Fin k → Mat r) (F : Vec k × Vec d → Mat r) (v : Vec r)
    (u : (Vec k × Vec d) × Vec k) :=
  (ContinuousLinearMap.id ℂ (Vec r) - projectStep a p (F u.1)) ((action N (-u.2)).mulVec v)

variable {F : Vec k × Vec d → Mat r} {x : Vec k × Vec d}

theorem residual_zero (hd : (F x).det ≠ 0) (v : Vec r) (c : Vec k) :
    residual a p N F v (x,c) = 0 ↔ (action N (-c)).mulVec v ∈ step a (F x) p := by
  let u := (action N (-c)).mulVec v
  change u - projectStep a p (F x) u = 0 ↔ u ∈ step a (F x) p
  rw [sub_eq_zero]
  exact ⟨fun he => he.symm ▸ FixedPart.projection_mem a (F x) p u,
    fun he => (SplitAnalytic.projector_fixes a _ hd p he).symm⟩

theorem Logs.residual_analytic (hn : Logs N) (ha : AnalyticAt ℂ F x) (hd : (F x).det ≠ 0) (v : Vec r) (c : Vec k) :
    AnalyticAt ℂ (residual a p N F v) (x,c) := by
  let P := fun u : (Vec k × Vec d) × Vec k => ContinuousLinearMap.id ℂ (Vec r) - projectStep a p (F u.1)
  have hp : AnalyticAt ℂ P (x,c) := analyticAt_const.sub (((analytic_projectStep a p hd).comp ha).comp_of_eq analyticAt_fst rfl)
  let A := fun u : (Vec k × Vec d) × Vec k => action N (-u.2)
  have hh : AnalyticAt ℂ A (x,c) := (analytic_action hn.commute hn.nilp (-c)).comp_of_eq analyticAt_snd.neg rfl
  have hv : AnalyticAt ℂ (fun u => (A u).mulVec v) (x,c) := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    change AnalyticAt ℂ (fun u => ∑ j, A u i j * v j) (x,c)
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hh i) j).fun_mul analyticAt_const
  exact ((ContinuousLinearMap.id ℂ (Vec r →L[ℂ] Vec r)).analyticAt_bilinear _).comp (hp.prod hv)

theorem Logs.residual_deriv (hn : Logs N) (x : Vec k × Vec d) (v : Vec r) (c z : Vec k) :
    HasDerivAt (fun t : ℂ => residual a p N F v (x,c+t•z))
      ((ContinuousLinearMap.id ℂ (Vec r)-projectStep a p (F x)) ((action N (-c)).mulVec (direction N v (-z)))) 0 := by
  let L := (ContinuousLinearMap.id ℂ (Vec r)-projectStep a p (F x)).comp (action N (-c)).mulVecLin.toContinuousLinearMap
  have hh := L.hasFDerivAt.comp_hasDerivAt 0 (phase_vec (generator N (-z)) v)
  refine hh.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  unfold residual
  dsimp only [Prod.fst,Prod.snd]
  rw [neg_add,← smul_neg,action_add hn.commute,action_smul,← mulVec_mulVec]
  rfl

end
end ZilberPink.Coordinates.JointCusp
