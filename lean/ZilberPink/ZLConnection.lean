import ZilberPink.ZLFrame

/-!
# The affine kernel test from a horizontal comparison

On the implicit germ the base is a linear projection. In the ambient
space the moving frame is the comparison times the marking. The
covariant derivative of this frame gives the horizontal rows.
-/

namespace ZilberPink.Coordinates.Variation.FrameChart

open Precision Separation Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r m b : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r}
    {x : Vec m} (F : V.FrameChart x) {s : Finset (Fin m)} {p : PolyField m}

def Projects (s : Finset (Fin m)) (p : PolyField m) (P : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∀ᶠ w in 𝓝 x, Locus.values p w - Locus.values p x ∈ Locus.free s →
    M.chart F.j (F.base (F.π w)) = P.mulVec w

theorem derivative_projects (C : Locus.Chart s p x) {P : Matrix (Fin n) (Fin m) ℂ}
    (h : F.Projects s p P) {w : Vec m} (hw : (Locus.atPoint p x).mulVec w ∈ Locus.free s) :
    fderiv ℂ (M.chart F.j ∘ F.base) 0 (fderiv ℂ F.π x w) = P.mulVec w := by
  obtain ⟨v,rfl⟩ := (C.tangent w).mpr hw
  let T := LinearMap.toContinuousLinearMap P.mulVecLin
  have ht : Tendsto C.c (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have he : ((M.chart F.j ∘ F.base) ∘ F.π) ∘ C.c =ᶠ[𝓝 0] T ∘ C.c := by
    filter_upwards [ht.eventually h,C.equation] with t hp hh
    apply hp
    rw [hh,add_sub_cancel_left]
    exact (Locus.range_directions s _).mp ⟨t,rfl⟩
  have hh := he.fderiv_eq (𝕜 := ℂ)
  have ha := F.analytic.comp_of_eq F.projection F.π₀
  rw [fderiv_comp _ (C.center.symm ▸ ha.differentiableAt) C.analytic.differentiableAt,
    fderiv_comp _ T.differentiableAt C.analytic.differentiableAt,C.center,
    fderiv_comp _ (F.π₀.symm ▸ F.analytic.differentiableAt) F.projection.differentiableAt,
    F.π₀,T.fderiv] at hh
  exact DFunLike.congr_fun hh v

theorem affineRows_of_connection (C : Locus.Chart s p x)
    {P : Matrix (Fin n) (Fin m) ℂ} (hp : F.Projects s p P)
    {c : Vec F.s → Mat r} {σ : Vec m → Mat r} (D : BaseDeRham (M.chart F.j ∘ F.base) c F.S)
    (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0) (hd : (c 0).det ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, c (F.π y) * F.θ y = σ y)
    {A : Matrix (Fin b) (Fin m) ℂ}
    (hA : ∀ w, A.mulVec w = 0 → derivativeAt σ x w + (∑ i, P.mulVec w i • D.Γ 0 i) * σ x = 0) :
    F.AffineRows s p A P := by
  refine ⟨(fderiv ℂ (M.chart F.j ∘ F.base) 0).toLinearMap,fun w hw hz => ?_⟩
  have hh := F.derivative_projects C hp hw
  refine ⟨hh,?_⟩
  have hf : derivativeAt (c ∘ F.π) x w = -((∑ i, P.mulVec w i • D.Γ 0 i) * (c ∘ F.π) x) := by
    rw [derivativeAt_comp (fun i j => F.π₀.symm ▸ (hc i j).differentiableAt)
      F.projection.differentiableAt,Function.comp_apply,F.π₀,D.horizontal.self_of_nhds,hh]
  have ht := markingForm_horizontal (c := c ∘ F.π)
    (fun i j => ((hc i j).comp_of_eq F.projection F.π₀).differentiableAt)
    (fun i j => (F.marking i j).differentiableAt)
    (by simpa only [Function.comp_apply,F.π₀] using hd) he hf
  rw [F.θ₀,inv_one,one_mul,hA w hz,mul_zero] at ht
  rw [ht]
  exact Submodule.zero_mem _

end
end ZilberPink.Coordinates.Variation.FrameChart
