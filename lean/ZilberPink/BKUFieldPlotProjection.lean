import ZilberPink.BKUFieldPlot
import ZilberPink.BaseDeRham

/-!
# Restricting ambient de Rham data to the arithmetic envelope

The change of parameters recovers the specialization germ in the
original affine coordinates. The connection still uses the
differentials of those coordinates.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X] {n s r : ℕ}
    {M : ProjectiveModel X n} (hM : M.StableOverAlgebraics) {x : X}
    (L : M.ImmersedPlot (whole X) x s)

/-- Parameters for the full germ of the arithmetic envelope inside
the chosen ambient plot. -/
structure FieldProjection where
  d : ℕ
  C : Specialization.Chart (M.chart L.j x) d
  reg : C.Regular
  f : Vec d → Vec s
  analytic : AnalyticAt ℂ f 0
  origin : f 0 = 0
  chart : (M.chart L.j ∘ L.g) ∘ f =ᶠ[𝓝 0] C.g
  lands : ∀ᶠ t in 𝓝 0, L.g (f t) ∈ (hM.envelope (ZilberPink.point x) : Set X)
  near : ∀ {H : X → Prop}, (∀ᶠ t in 𝓝 0, H (L.g (f t))) →
    M.Near x (fun y => y ∈ (hM.envelope (ZilberPink.point x) : Set X) → H y)

theorem StableOverAlgebraics.exists_fieldProjection : Nonempty (FieldProjection hM L) := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  obtain ⟨d,C,U,hC,_,he⟩ := hM.exists_fieldPlot hj
  let f := L.q ∘ C.g
  have ha : AnalyticAt ℂ f 0 := L.analytic.comp_of_eq C.analytic C.center
  have h₀ : f 0 = 0 := by simp only [f,Function.comp_apply,C.center,L.origin]
  have hg : ∀ᶠ t in 𝓝 0, L.g (f t) = U.g t := by
    have hr : M.Near (U.g 0) (fun y => L.g (L.q (M.chart L.j y)) = y) := by
      rw [U.center]
      exact L.recovers.mono fun _ h => (h (mem_univ _)).2
    filter_upwards [U.plot.eventually_of_near hr,he] with t ht he
    change L.g (L.q (C.g t)) = U.g t
    rw [← he]
    exact ht
  refine ⟨⟨d,C,hC,f,ha,h₀,?_,?_,?_⟩⟩
  · filter_upwards [hg,he] with t ht he
    exact (congrArg (M.chart L.j) ht).trans he
  · filter_upwards [hg,U.lands] with t ht hl
    exact ht.symm ▸ hl
  intro H hh
  apply U.toLocalPlot.near_on_of_eventually (hM.le_envelope (ZilberPink.point x) (mem_singleton x))
  filter_upwards [hg,hh] with t ht hh
  exact ht ▸ hh

namespace FieldProjection

variable {hM L} (P : FieldProjection hM L)

theorem tendsto : Tendsto P.f (𝓝 0) (𝓝 0) := by
  simpa only [P.origin] using P.analytic.continuousAt.tendsto

/-- Restriction of the ambient flag frame and connection. The coefficients
in the original differentials are simply composed with the parameter map. -/
def pullback {c S : Vec s → Mat r} (D : BaseDeRham (M.chart L.j ∘ L.g) c S)
    (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0) : BaseDeRham P.C.g (c ∘ P.f) (S ∘ P.f) := by
  have hr (i : Fin n) : RegularOverAlgebraics P.C.g (fun t => (M.chart L.j ∘ L.g) (P.f t) i) := by
    refine ⟨MvPolynomial.X i,1,?_⟩
    filter_upwards [P.chart] with t ht
    simpa only [MvPolynomial.eval₂_one,ne_eq,one_ne_zero,not_false_eq_true,true_and,
      MvPolynomial.eval₂_X,div_one,Function.comp_apply] using congrFun ht i
  refine ⟨D.Γ ∘ P.f,fun i j => (D.flagRegular i j).pullback P.C.analytic.continuousAt P.tendsto hr,
    fun k i j => (D.connectionRegular k i j).pullback P.C.analytic.continuousAt P.tendsto hr,?_⟩
  have hw := L.plot.analytic_chart L.chart.self_of_nhds
  have hdiff : ∀ᶠ t in 𝓝 (0 : Vec P.d), ∀ i j, DifferentiableAt ℂ (fun v => c v i j) (P.f t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      P.tendsto.eventually ((hc i j).eventually_analyticAt.mono fun _ h => h.differentiableAt)
  filter_upwards [P.analytic.eventually_analyticAt,P.tendsto.eventually hw.eventually_analyticAt,hdiff,
    P.tendsto.eventually D.horizontal,P.chart.eventuallyEq_nhds] with t hp hw hc hh he v
  rw [derivativeAt_comp hc hp.differentiableAt,hh,← he.fderiv_eq,
    fderiv_comp t hw.differentiableAt hp.differentiableAt]
  rfl

@[simp] theorem pullback_Γ {c S : Vec s → Mat r} (D : BaseDeRham (M.chart L.j ∘ L.g) c S)
    (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0) :
    (P.pullback D hc).Γ = D.Γ ∘ P.f := rfl

end FieldProjection

end
end ZilberPink.Coordinates.ProjectiveModel
