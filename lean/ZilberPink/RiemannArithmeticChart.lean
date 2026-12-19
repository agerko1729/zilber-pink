import ZilberPink.RiemannArithmeticParameter
import ZilberPink.RiemannMomentGrowth

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open RiemannCover Function Set Filter PathCover
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} (G : M.CurveProjection P)

private def planeSheets : Sheets G.planeMap :=
  let w : punctured P := ⟨P.finite_toSet.exists_notMem.choose,P.finite_toSet.exists_notMem.choose_spec⟩
  (exists_sheets G.planeCover w (G.plane_finite w)).some

private theorem planeControlled (i : Fin n) :
    G.planeSheets.Controlled (fun t => M.chart G.j (M.value t) i) := by
  refine ⟨fun t => ?_,?_⟩
  · let A := G.planeSheets.A
    let L := A.chart t
    obtain ⟨b,hb,he⟩ := G.local_form (M.value t)
    have ha : AnalyticAt ℂ (fun z => b z i) (G.planeMap t).val := analyticAt_pi_iff.mp hb i
    have hc : Tendsto L.lift (𝓝 (G.planeMap t).val) (𝓝 t) := by
      simpa only [(A.chart t).recover (A.mem t)] using (A.chart t).cont.tendsto (A.proj t)
    have hh : ∀ᶠ v in 𝓝 t, M.chart G.j (M.value v) = b (G.planeMap v).val :=
      (M.eventually_point_iff (M.value t) _).mpr he
    refine ha.congr ?_
    filter_upwards [hc.eventually hh,L.open_domain.eventually_mem (L.project (A.mem t))] with y hy hu
    have he' : (G.planeMap (L.lift y)).val = y := L.proj y hu
    rw [he'] at hy
    exact (congrFun hy i).symm
  obtain ⟨p,hp,he⟩ := G.monic i
  exact Moments.monic_grows hp fun y => he (M.value y)

def planeCoordinates : G.planeSheets.CoordinatesOn n where
  v := M.chart G.j ∘ M.value
  controlled := G.planeControlled
  separates _ _ _ he := congrArg M.point (eq_of_chart_eq (G.coord_ne _) (G.coord_ne _) he)

/-- Coordinates of the specified curve, with its own parameter in position zero. -/
abbrev planeModel := Model.of G.planeCoordinates

theorem Arithmetic.arithmetic_planeModel {G : M.CurveProjection P} (h : G.Arithmetic) :
    G.planeModel.IsArithmetic := by
  intro σ y
  refine ⟨M.point (h.stable.act σ (M.value y)),funext fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact h.apply_coord σ (M.value y)
  | succ j => exact congrFun (h.stable.chart_act σ (G.coord_ne (M.value y))).2 j

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
