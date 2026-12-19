import ZilberPink.AAYLog

/-!
# Tangent images in logarithmic coordinates

On a smooth prime germ, a map with values in a linear
subspace sends tangent vectors to that subspace. The
logarithm preserves the rank of the marking differential.
-/

namespace ZilberPink.Precision.Locus

open Filter Separation Coordinates MvPolynomial PrimeChart
open scoped Topology Matrix.Norms.Frobenius

theorem Chart.differential_le_of_germ {m r : ℕ} {p : PolyField m} {s : Finset (Fin m)} {x : Vec m}
    (C : Chart s p x) (hz : ∀ j ∈ s, eval x (p j) = 0) {F : Vec m → Mat r} (hf : AnalyticAt ℂ F x)
    (W : Submodule ℂ (Mat r)) (h : ∀ᶠ y in 𝓝 x, y ∈ PrimeChart.locus C.prime → F y ∈ W) :
    (zariskiTangent C.prime x).map (fderiv ℂ F x).toLinearMap ≤ W := by
  obtain ⟨N,hN⟩ := W.exists_isCompl
  let Q := LinearMap.toContinuousLinearMap (N.projection W hN.symm)
  have hQ (T) : Q T = 0 ↔ T ∈ W := Submodule.projection_apply_eq_zero_iff hN.symm
  have ht : Tendsto C.c (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have he : Q ∘ (F ∘ C.c) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually h,C.eventually_locus hz] with t h hv
    exact (hQ _).mpr (h hv)
  have hd := he.fderiv_eq (𝕜 := ℂ)
  have hcf : HasFDerivAt F (fderiv ℂ F x) (C.c 0) := by rw [C.center]; exact hf.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (Q ∘ (F ∘ C.c)) (Q.comp ((fderiv ℂ F x).comp (fderiv ℂ C.c 0))) 0 :=
    Q.hasFDerivAt.comp _ (hcf.comp _ C.analytic.differentiableAt.hasFDerivAt)
  have hzero : fderiv ℂ (fun _ : Vec (dimension s) => (0 : Mat r)) 0 = 0 := fderiv_const_apply _
  have hd' := hcomp.fderiv.symm.trans (hd.trans hzero)
  rw [C.zariskiTangent_eq hz]
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  exact (hQ _).mp (DFunLike.congr_fun hd' v)

end ZilberPink.Precision.Locus

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

open scoped Matrix.Norms.Frobenius

private theorem finrank_comp_le {s : ℕ} (U : Submodule ℂ (Vec s)) (f : Vec s →L[ℂ] Mat r) (g : Mat r →L[ℂ] Mat r) :
    Module.finrank ℂ (U.map (g.comp f).toLinearMap) ≤ Module.finrank ℂ (U.map f.toLinearMap) := by
  have h : U.map (g.comp f).toLinearMap ≤ (U.map f.toLinearMap).map g.toLinearMap := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨f v,⟨v,hv,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

variable (K : GroupLog V.weight V.label)

theorem logMark_rank : ∀ᶠ w in 𝓝 (D.graph x), ∀ U : Submodule ℂ (Vec ν),
    Module.finrank ℂ (U.map (fderiv ℂ (D.logMark K) w).toLinearMap) =
      Module.finrank ℂ (U.map (derivativeAt D.marking w)) := by
  have ht := D.marking_one ▸ D.marking_analytic.continuousAt.tendsto
  filter_upwards [D.marking_analytic.eventually_analyticAt,D.logMark_derivative K,ht.eventually K.analytic.eventually_analyticAt]
    with w hw hd hK U
  rw [← fderiv_matrix hw.differentiableAt]
  apply le_antisymm
  · have he : fderiv ℂ (D.logMark K) w = (fderiv ℂ K.K (D.marking w)).comp (fderiv ℂ D.marking w) :=
      fderiv_comp _ hK.differentiableAt hw.differentiableAt
    rw [he]
    exact finrank_comp_le _ _ _
  · rw [hd]
    exact finrank_comp_le _ _ _

theorem logMark_differential_one : ∀ᶠ w in 𝓝 (D.graph x), D.marking w = 1 →
    (fderiv ℂ (D.logMark K) w).toLinearMap = derivativeAt D.marking w := by
  filter_upwards [D.marking_analytic.eventually_analyticAt,D.logMark_derivative K] with w hw hd h
  have hz : D.logMark K w = 0 := by rw [logMark,Function.comp_apply,h,K.identity]
  have he : fderiv ℂ NormedSpace.exp (0 : Mat r) = ContinuousLinearMap.id ℂ (Mat r) := hasFDerivAt_exp_zero.fderiv
  rw [← fderiv_matrix hw.differentiableAt,hd,hz,he,ContinuousLinearMap.id_comp]


end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
