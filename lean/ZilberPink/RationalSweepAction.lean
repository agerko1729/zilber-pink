import ZilberPink.AALArithmeticCurve
import ZilberPink.AffinePrincipalImmersion
import ZilberPink.RationalPowerAction

/-!
# Equivariance of an arithmetic finite projection
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open AffinePrincipal PrimeChart.ArithmeticProjection
noncomputable section
variable {A : ModelObj} {d : ℕ} {G : A.M.CoverProjection d}
    {hA : A.M.StableOverAlgebraics} (hG : G.Arithmetic hA)

include hG in
theorem Arithmetic.source_stable : G.sourceModel.M.StableOverAlgebraics := by
  intro σ x
  obtain ⟨c,hc,he⟩ := hA.act_spec σ x.val
  exact ⟨⟨hA.act σ x.val,hG.2.2 σ x.val x.property⟩,c,hc,he⟩

theorem Arithmetic.source_act (σ : ArithmeticAut) (x : G.sourceModel.X) :
    (hG.source_stable.act σ x).val = hA.act σ x.val :=
  (A.M.sameCoordinates_restrictOpen G.openU).act_eq hG.source_stable hA σ x

theorem project_coordinate (x : G.sourceModel.X) (i : Fin d) :
    vec G.p (G.project x) i = MvPolynomial.eval (A.M.chart G.j x.val) (G.equations i) := by
  unfold project vec
  rw [back_into]
  exact G.eval_proj (G.liftPoint x) i

theorem Arithmetic.project_act (hB : G.targetModel.M.StableOverAlgebraics)
    (σ : ArithmeticAut) (x : G.sourceModel.X) :
    G.project (hG.source_stable.act σ x) = hB.act σ (G.project x) := by
  apply vec_injective G.p
  rw [vec_act _ _ hB]
  funext i
  rw [Function.comp_apply,project_coordinate,project_coordinate,hG.source_act,
    (hA.chart_act σ (G.coord_ne x.val x.property)).2,eval_arithmetic σ _ (hG.2.1 i)]

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
