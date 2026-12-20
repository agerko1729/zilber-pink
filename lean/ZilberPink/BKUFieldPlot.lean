import ZilberPink.ArithmeticLocalPlot
import ZilberPink.CoefficientMotionTangent
import ZilberPink.SPLoci
import ZilberPink.SheetDescent
import ZilberPink.TupleDerivative

/-!
# An immersed parametrization of the arithmetic envelope at its defining point

The plot retains the requested projective chart and the given
specialization germ. The inverse on the envelope is a translated
coordinate projection, as in `PrimeChartPlot`.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics

open Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [T1Space X] {n d : ℕ} {M : ProjectiveModel X n}
    (hM : M.StableOverAlgebraics) {x : X} {j : Fin n}

theorem fieldPlot_of_chart (hj : M.rep x j ≠ 0) (C : Specialization.Chart (M.chart j x) d) :
    ∃ L : M.ImmersedPlot (hM.envelope (ZilberPink.point x)) x d,
      L.j = j ∧ M.chart j ∘ L.g =ᶠ[𝓝 0] C.g := by
  classical
  let Y := hM.envelope (ZilberPink.point x)
  have hx : x ∈ (Y : Set X) := hM.le_envelope (ZilberPink.point x) (mem_singleton _)
  let P := fun (t : Vec d) y => y ∈ (Y : Set X) ∧ M.rep y j ≠ 0 ∧ M.chart j y = C.g t
  let f := fun t => if ht : ∃ y, P t y then ht.choose else x
  have hf (t) (ht : ∃ y, P t y) : P t (f t) := by
    simpa only [f,dif_pos ht] using ht.choose_spec
  have ht : Tendsto C.g (𝓝 0) (𝓝 (M.chart j x)) := by
    simpa only [C.center] using C.analytic.continuousAt.tendsto
  have hh := hM.eventually_chart_of_specializes (hM.envelope_defined (ZilberPink.point x)) hx hj
  have hm : ∀ᶠ t in 𝓝 0, P t (f t) := by
    filter_upwards [C.lands,ht.eventually hh] with t hl he
    exact hf t (he hl)
  have hl := hm.mono fun _ h => h.2.1
  have he : M.chart j ∘ f =ᶠ[𝓝 0] C.g := hm.mono fun _ h => h.2.2
  let q := fun w : Vec n => w ∘ C.idx - M.chart j x ∘ C.idx
  have hq : AnalyticAt ℂ q (M.chart j x) :=
    (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (C.idx i)).sub analyticAt_const
  have h₀ : f 0 = x := eq_of_chart_eq hl.self_of_nhds hj (he.eq_of_nhds.trans C.center)
  have hr : M.Near x (fun y => y ∈ (Y : Set X) → M.rep y j ≠ 0 ∧ f (q (M.chart j y)) = y) := by
    refine ⟨j,hj,_,C.recover,fun y hy hw hyY => ?_⟩
    have hey := hw ((M.mem_arithmeticClosure_iff_chart hj hy).mp hyY)
    have hg := hf (q (M.chart j y)) ⟨y,hyY,hy,hey.symm⟩
    exact ⟨hy,eq_of_chart_eq hg.2.1 hy (hg.2.2.trans hey)⟩
  have hi : Function.Injective (fderiv ℂ (M.chart j ∘ f) 0) := by
    rw [he.fderiv_eq]
    intro u v huv
    rw [← ArithmeticDerivation.chart_projection C u,← ArithmeticDerivation.chart_projection C v,huv]
  let L : M.ImmersedPlot Y x d :=
    ⟨⟨j,f,q,⟨j,hl,C.analytic.congr he.symm⟩,h₀,hm.mono (fun _ h => h.1),hq,sub_self _,hr⟩,hl,hi⟩
  exact ⟨L,rfl,he⟩

/-- In these coordinates the derivatives of the specialization chart
are regular over the algebraic numbers in the moving tuple. -/
theorem exists_fieldPlot (hj : M.rep x j ≠ 0) :
    ∃ (d : ℕ) (C : Specialization.Chart (M.chart j x) d)
      (L : M.ImmersedPlot (hM.envelope (ZilberPink.point x)) x d),
      C.Regular ∧ L.j = j ∧ M.chart j ∘ L.g =ᶠ[𝓝 0] C.g := by
  obtain ⟨d,C,hC⟩ := Specialization.exists_regular_chart (M.chart j x)
  obtain ⟨L,hj',he⟩ := hM.fieldPlot_of_chart hj C
  exact ⟨d,C,L,hC,hj',he⟩

end
end ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics
