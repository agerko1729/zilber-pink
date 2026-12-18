import ZilberPink.GermAnalytic
import ZilberPink.LowerGrade
import ZilberPink.VariationGauge
import ZilberPink.LocalLattice
import ZilberPink.LowerEquations
import ZilberPink.PeriodDomain
import ZilberPink.SpecialGerm

/-!
# Analytic equations for the inverse image of a point-group orbit

A rational group contains all nearby Hodge tori on the plot.
Express the moving filtration in a lowering gauge and compare
the gradings. Linear tests on the resulting strictly lowering
matrix give holomorphic equations with a controlled count.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {r d k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {R : Vec d → Mat r}

private theorem analytic_lower_equations (hB : B.det ≠ 0) (h₀ : R 0 = 1)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => R t i j) 0) (q : Mat r →ₗ[ℂ] Vec k) :
    AnalyticAt ℂ (fun t => q (grade w a (B * (R t)⁻¹) - grade w a B)) 0 := by
  let F := fun t => B * (R t)⁻¹
  have hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0 :=
    analytic_mul_frame (A := fun _ => B) (fun _ _ => analyticAt_const)
      (analytic_inverse_frame ha (by simp [h₀]))
  have hd : (F 0).det ≠ 0 := by simpa [F, h₀] using hB
  have hg : ∀ i j, AnalyticAt ℂ (fun t => grade w a (F t) i j) 0 :=
    analytic_mul_frame (analytic_mul_frame hF (fun _ _ => analyticAt_const)) (analytic_inverse_frame hF hd)
  let H : Vec d → Fin r → Fin r → ℂ := fun t i j => grade w a (F t) i j - grade w a B i j
  have hh : AnalyticAt ℂ H 0 :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (hg i j).sub analyticAt_const
  let D : (Fin r → Fin r → ℂ) →ₗ[ℂ] Vec k := q
  exact ((LinearMap.toContinuousLinearMap D).analyticAt _).comp hh

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {i x : X} (hi : x ∈ V.patch i)
    {G : Set (Mat r)}

include hs hi in
/-- On the part of the neighborhood where the marked group is
contained in G, the common zeros are exactly the inverse image
of the complex orbit of the point group at x. -/
theorem exists_orbit_equations (hG : RationalGroup G) (hx : V.markedGroup i x ⊆ G) :
    ∃ (k : ℕ) (F : X → Vec k), M.GermAnalytic F x ∧ F x = 0 ∧
      (k : ℤ) = Filtered.rank (parabolicSpace V.label (V.H i x)) (lieSpace hG) -
        V.pointOrbitRank x ∧
      M.Near x (fun y => V.markedGroup i y ⊆ G → (F y = 0 ↔ y ∈ V.flagOrbit i x)) := by
  let B := V.H i x
  have hB := V.polarized i x hi
  have hH := V.markedGroup_rational hi
  have hT : hodgeTorus V.weight V.label B ⊆ V.markedGroup i x := torus_le_pointGroup _ _ _
  obtain ⟨k, q, hk, hq⟩ := exists_lower_equations hH hG hx hB.basis hT
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hpi : P.g 0 ∈ V.patch i := P.center.symm ▸ hi
  obtain ⟨_, hL, hLT, _⟩ := V.exists_group_on_plot (whole X) P.plot
    ((P.plot.eventually_of_near (V.openPatch _ _ hpi)).and P.lands)
  obtain ⟨R, ha, h₀, he⟩ := V.exists_plot_gauge P.plot hpi hL hLT
  rw [P.center] at he
  let T := fun t => grade V.weight V.label (B * (R t)⁻¹) - grade V.weight V.label B
  let φ := fun t => q (T t)
  have hφ : AnalyticAt ℂ φ 0 := analytic_lower_equations hB.basis h₀ ha q
  have hz : φ 0 = 0 := by simp [φ, T, h₀]
  let f := P.q ∘ M.chart P.j
  have hf : M.GermAnalytic f x := P.germAnalytic_parameters
  have hf₀ : f x = 0 := P.origin
  refine ⟨k, φ ∘ f, hf.comp (hf₀.symm ▸ hφ), by rw [Function.comp_apply, hf₀, hz],
    by rw [V.chart_orbitRank hi]; exact hk, ?_⟩
  have ht : Tendsto (f ∘ M.value) (𝓝 (M.point x)) (𝓝 0) := by
    simpa only [Function.comp_apply, ProjectiveModel.value_point, hf₀] using hf.continuousAt.tendsto
  have hh := (M.eventually_point_iff _ _).mp (ht.eventually he)
  refine ((V.openPatch i x hi).and (P.recovers.and hh)).mono fun y hy hsub => ?_
  have hrec : P.g (f y) = y := (hy.2.1 (mem_univ _)).2
  obtain ⟨hd, hl, _, hflag⟩ := hy.2.2
  change (R (f y)).det ≠ 0 at hd
  change ∀ j l, V.label l ≤ V.label j → R (f y) j l = (1 : Mat r) j l at hl
  change ∀ p, step V.label (V.H i (P.g (f y))) p = step V.label (B * (R (f y))⁻¹) p at hflag
  rw [hrec] at hflag
  have hR := hG.lower_gauge_mem_of_torus hB (hT.trans hx) hd hl (V.polarized i y hy.1)
    ((torus_le_pointGroup _ _ _).trans hsub) (fun p => (hflag p).symm)
  have hm : T (f y) ∈ lieSpace hG := (hG.lower_grade_mem_iff hB (hT.trans hx) hd hl).mpr hR
  change q (T (f y)) = 0 ↔ _
  rw [hq _ hm (fun _ _ h => lower_grade_entry V.weight hB.basis hd hl h)]
  refine ((hH.lower_grade_mem_iff hB hT hd hl).trans
    (hH.lower_gauge_mem_iff_orbit hB hT hd hl)).trans ?_
  constructor
  · rintro ⟨A, hA, heq⟩
    exact ⟨hy.1, A, hA, fun p => (columnSpace_mul _ _ _).symm.trans ((heq p).symm.trans (hflag p).symm)⟩
  · rintro ⟨_, A, hA, heq⟩
    exact ⟨A, hA, fun p => (hflag p).symm.trans ((heq p).symm.trans (columnSpace_mul _ _ _).symm)⟩

end Variation
end ZilberPink.Coordinates
