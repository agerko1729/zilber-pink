import ZilberPink.CuspEquationsImplicit
import ZilberPink.CuspEquationsProject
import ZilberPink.CuspEquationsResidual

/-! # Analytic recovery of the normalized offset of simultaneous Hodge classes -/

namespace ZilberPink.Coordinates.JointCusp.OffsetProjection

open WeightEstimate NormedSpace Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {k d r : ℕ} {I : Type} [Fintype I] {N : Fin k → Mat r} {v : I → Vec r} {w p : ℤ} {a : Fin r → ℤ}
    {F : Vec k × Vec d → Mat r} {M : Mat r} {D : Chains M} (P : OffsetProjection N v)

def system (a : Fin r → ℤ) (p : ℤ) (F : Vec k × Vec d → Mat r) (u : (Vec k × Vec d) × Vec k) :=
  (u.2 - P.J u.2, fun i => residual a p N F (v i) u)

theorem analytic_system (hn : Logs N) (ha : AnalyticAt ℂ F 0) (hd : (F 0).det ≠ 0) (b : Vec k) :
    AnalyticAt ℂ (P.system a p F) (0,b) :=
  (analyticAt_snd.sub ((P.J.analyticAt _).comp analyticAt_snd)).prod
    (analyticAt_pi_iff.mpr fun i => hn.residual_analytic ha hd (v i) b)

theorem recover (h : Grading D w a (F 0) N) (hw : w = 2*p) (ha : AnalyticAt ℂ F 0)
    (hv : ∀ i, star (v i) = v i) (ht : ∀ i, v i ∈ D.level 0) {b : Vec k} (hb : P.system a p F (0,b) = 0) :
    ∃ u : Vec k × Vec d → Vec k, AnalyticAt ℂ u 0 ∧ u 0 = b ∧
      ∀ᶠ y in 𝓝 ((0:Vec k × Vec d),b), P.system a p F y = 0 → u y.1 = y.2 := by
  have h₁ (i) : (action N (-b)).mulVec (v i) ∈ step a (F 0) p :=
    (residual_zero h.lim.det _ _).mp (congrFun (congrArg Prod.snd hb) i)
  rw [← hb]
  refine ComplexGerms.vertical_recovery (P.analytic_system h.logs ha h.lim.det b) ?_
  intro z hz
  let A := ContinuousLinearMap.id ℂ (Vec k)-P.J
  let B := ContinuousLinearMap.id ℂ (Vec r)-projectStep a p (F 0)
  have ha : HasDerivAt (fun t : ℂ => A (b+t•z)) (A z) 0 := by
    have he : HasDerivAt (fun t : ℂ => b+t•z) z 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0:ℂ)).smul_const z).const_add b
    exact A.hasFDerivAt.comp_hasDerivAt 0 he
  have hh : HasDerivAt (fun t : ℂ => P.system a p F (0,b+t•z))
      (A z,fun i => B ((action N (-b)).mulVec (direction N (v i) (-z)))) 0 :=
    ha.prodMk (hasDerivAt_pi.mpr fun i => h.logs.residual_deriv 0 (v i) b z)
  have he := hh.unique hz
  have hj : z = P.J z := sub_eq_zero.mp (congrArg Prod.fst he)
  have hc : tupleMap N v (-z) = 0 := by
    funext i
    apply h.offset_injective hw (hv i) (ht i) (h₁ i)
    let u := (action N (-b)).mulVec (direction N (v i) (-z))
    have hh : u = projectStep a p (F 0) u := sub_eq_zero.mp (congrFun (congrArg Prod.snd he) i)
    change u ∈ stepSpace a (F 0) p
    rw [hh]
    exact FixedPart.projection_mem ..
  have hu := P.kill (-z) hc
  rwa [map_neg,neg_eq_zero,← hj] at hu

end
end ZilberPink.Coordinates.JointCusp.OffsetProjection
