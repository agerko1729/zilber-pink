import ZilberPink.AlgebraicLocalEquivalence
import ZilberPink.Plucker

/-!
# Smoothness in projective coordinates and regular local rings

Selecting a nonsingular row minor of an immersed chart produces
the coordinate sections required by the smoothness condition.
-/

namespace ZilberPink.Coordinates.ProjectiveModel
open Set Filter ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (Y : Subvariety X) {x : X} (hx : x ∈ (Y : Set X)) {j : Fin n} (hj : M.rep x j ≠ 0)

private theorem select_coordinates {k : ℕ} {g : Vec k → Vec n}
    (hg : AnalyticAt ℂ g 0) (hi : Function.Injective (fderiv ℂ g 0)) :
    ∃ (i : Fin k → Fin n) (E : Vec k ≃L[ℂ] Vec k),
      HasStrictFDerivAt (fun t => g t ∘ i) E.toContinuousLinearMap 0 := by
  classical
  let H := fderiv ℂ g 0
  let A := LinearMap.toMatrix' H.toLinearMap
  have ha : LinearIndependent ℂ A.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro u v he
    apply hi
    simpa only [A,LinearMap.toMatrix'_mulVec] using he
  obtain ⟨i,hd⟩ : ∃ i, Plucker.minors A i ≠ 0 := by
    by_contra! hz
    exact Plucker.minors_ne_zero ha (funext hz)
  let π : Vec n →L[ℂ] Vec k := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i j)
  let D := π.comp H
  have he (v) : (A.submatrix i id).mulVec v = D v := by
    change π (A.mulVec v) = _
    rw [show A = LinearMap.toMatrix' H.toLinearMap from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  have hD : Function.Injective D.toLinearMap := by
    intro u v h
    exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hd)) ((he u).trans (h.trans (he v).symm))
  let E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hD,LinearMap.injective_iff_surjective.mp hD⟩).toContinuousLinearEquiv
  exact ⟨i,E,π.hasStrictFDerivAt.comp 0 hg.hasStrictFDerivAt⟩

variable [IrreducibleSpace X]

theorem smoothOfDim_of_immersedPlots {k : ℕ}
    (h : ∀ x, Nonempty (M.ImmersedPlot (whole X) x k)) : M.SmoothOfDim k := by
  intro x
  obtain ⟨P⟩ := h x
  let j := P.j
  have hj : M.rep x j ≠ 0 := by simpa only [P.center] using P.chart.self_of_nhds
  let g := M.chart j ∘ P.g
  have hg : AnalyticAt ℂ g 0 := P.plot.analytic_chart P.chart.self_of_nhds
  obtain ⟨i,E,hd⟩ := select_coordinates hg P.immersed
  let u := M.chart j x ∘ i
  let J := fun t => g t ∘ i
  have hJ : AnalyticAt ℂ J 0 := analyticAt_pi_iff.mpr fun a => analyticAt_pi_iff.mp hg (i a)
  have hc : J 0 = u := by simp only [J,g,Function.comp_apply,P.center,u]
  let L := hd.localInverse J E 0
  have hL : AnalyticAt ℂ L u := hc ▸
    (hd.toOpenPartialHomeomorph J).analyticAt_symm' hd.mem_toOpenPartialHomeomorph_source
      hJ hd.hasFDerivAt.fderiv
  have hL₀ : L u = 0 := hc ▸ hd.localInverse_apply_image
  have ht : Tendsto L (𝓝 u) (𝓝 0) := hL₀ ▸ hL.continuousAt.tendsto
  refine ⟨j,hj,i,g ∘ L,hg.comp_of_eq hL hL₀,?_,?_⟩
  · have he : ∀ᶠ t in 𝓝 u, J (L t) = t := hc ▸ hd.eventually_right_inverse
    filter_upwards [he,ht.eventually P.chart] with t he ht
    exact ⟨he,P.g (L t),ht,rfl⟩
  have hq : Tendsto P.q (𝓝 (M.chart j x)) (𝓝 0) := P.origin ▸ P.analytic.continuousAt.tendsto
  obtain ⟨W,hW,hw⟩ := P.recovers.in_chart hj
  refine ⟨j,hj,_,inter_mem hW (hq.eventually hd.eventually_left_inverse),fun y hy h' => ⟨hy,?_⟩⟩
  have h₂ : P.g (P.q (M.chart j y)) = y := (hw y hy h'.1 (mem_univ _)).2
  have h₁ : L (J (P.q (M.chart j y))) = P.q (M.chart j y) := h'.2
  simp only [J,g,Function.comp_apply,h₂] at h₁
  change M.chart j (P.g (L (M.chart j y ∘ i))) = M.chart j y
  rw [h₁,h₂]

theorem smooth_iff_regularLocalRing :
    M.Smooth ↔ ∀ (x : X) (j : Fin n) (h : M.rep x j ≠ 0),
      IsRegularLocalRing (M.localRing (whole X) (mem_univ x) h) := by
  constructor
  · intro h x j hj
    exact (M.regularLocalRing_iff_immersedPlot (whole X) (mem_univ x) hj).mpr
      (SmoothOfDim.immersedPlot h.2 x)
  intro h
  refine ⟨M.height_lt_top _,M.smoothOfDim_of_immersedPlots fun x => ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! hn
    exact M.nonzero x (funext hn)
  exact (M.regularLocalRing_iff_immersedPlot (whole X) (mem_univ x) hj).mp (h x j hj)

end
end ZilberPink.Coordinates.ProjectiveModel
