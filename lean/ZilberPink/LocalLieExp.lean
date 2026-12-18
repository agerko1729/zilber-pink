import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import ZilberPink.DetectorAnalytic
import ZilberPink.LinearDetector
import ZilberPink.RealParabolic

/-!
# Exponential coordinates near the identity of a rational group

In exponential coordinates the line detector equations vanish on
the Lie space. The kernel of their differential at zero is contained
in that space. Adjoining a projection onto the Lie space gives local
injectivity, so there are no other nearby solutions.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Filter NormedSpace
open scoped Topology Matrix.Norms.Frobenius

private theorem eventually_mem_of_equations {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (L : Submodule ℂ E) {f : E → F} (ha : AnalyticAt ℂ f 0)
    (hz : ∀ x ∈ L, f x = 0) (hk : ∀ x, fderiv ℂ f 0 x = 0 → x ∈ L) :
    ∀ᶠ x in 𝓝 0, f x = 0 → x ∈ L := by
  letI := FiniteDimensional.complete ℂ E
  obtain ⟨N, hN⟩ := L.exists_isCompl
  let P := LinearMap.toContinuousLinearMap (L.projection N hN)
  have hP (x : E) : P x ∈ L := Submodule.projection_apply_mem hN x
  have he (x : E) (hx : x ∈ L) : P x = x := Submodule.projection_apply_left hN ⟨x, hx⟩
  let J := fun x => (P x, f x)
  let D := P.prod (fderiv ℂ f 0)
  have hd : HasStrictFDerivAt J D 0 := P.hasStrictFDerivAt.prodMk ha.hasStrictFDerivAt
  have hi : D.toLinearMap.ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    change (P x, fderiv ℂ f 0 x) = (0, 0) at hx
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hx
    exact (he x (hk x h₂)).symm.trans h₁
  obtain ⟨A, hA⟩ := D.toLinearMap.exists_leftInverse_of_injective hi
  let B := LinearMap.toContinuousLinearMap A
  let I := ContinuousLinearEquiv.refl ℂ E
  have hB : B.comp D = I.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => DFunLike.congr_fun hA x
  have hj : HasStrictFDerivAt (B ∘ J) I.toContinuousLinearMap 0 :=
    hB ▸ B.hasStrictFDerivAt.comp 0 hd
  have ht : Tendsto P (𝓝 0) (𝓝 0) := by simpa only [map_zero] using P.continuous.tendsto 0
  filter_upwards [hj.eventually_left_inverse, ht.eventually hj.eventually_left_inverse] with x hx hy hfx
  have hjx : J (P x) = J x := by simp only [J, he _ (hP x), hz _ (hP x), hfx]
  have hpx : P x = x := hy.symm.trans ((congrArg (hj.localInverse (B ∘ J) I 0 ∘ B) hjx).trans hx)
  exact hpx ▸ hP x

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)

private theorem analyticAt_detector_exp (D : Tensor.LineDetector G) :
    AnalyticAt ℂ (fun X : Mat r => (Tensor.rho D.m D.k (exp X)).mulVec D.v) 0 := by
  let e := (Module.finBasis ℂ (Mat r)).equivFun.toContinuousLinearEquiv
  have ha (i j : Fin r) : AnalyticAt ℂ (fun t => exp (e.symm t) i j) (e 0) := by
    let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
    exact (p.analyticAt _).comp ((exp_analytic _).comp (e.symm.analyticAt _))
  apply AnalyticAt.pi
  intro i
  change AnalyticAt ℂ (fun X : Mat r => ∑ j, Tensor.rho D.m D.k (exp X) i j * D.v j) 0
  refine Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_mul ?_ analyticAt_const
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    (Tensor.rho_analyticAt D.m D.k ha i j).comp (e.analyticAt 0)

/-- In a neighborhood of zero the exponential detects Lie membership. -/
theorem eventually_mem_lie_of_exp :
    ∀ᶠ X in 𝓝 (0 : Mat r), exp X ∈ G ↔ X ∈ lieSpace hG := by
  obtain ⟨D⟩ := Tensor.exists_lineDetector hG
  let f := fun X : Mat r => (Tensor.rho D.m D.k (exp X)).mulVec D.v
  have hf : AnalyticAt ℂ f 0 := analyticAt_detector_exp D
  let L := Submodule.span ℂ {D.v}
  obtain ⟨N, hN⟩ := L.exists_isCompl
  let Q := LinearMap.toContinuousLinearMap (N.projection L hN.symm)
  have hQ (v : Tensor.Word r D.m D.k → ℂ) : Q v = 0 ↔ ∃ c : ℂ, c • D.v = v :=
    (Submodule.projection_apply_eq_zero_iff hN.symm).trans Submodule.mem_span_singleton
  have hz (X : Mat r) (hX : exp X ∈ G) : Q (f X) = 0 := by
    obtain ⟨_, c, _, hc⟩ := (D.detects _).mp hX
    exact (hQ _).mpr ⟨c, hc.symm⟩
  have hk (X : Mat r) (hX : fderiv ℂ (Q ∘ f) 0 X = 0) : X ∈ lieSpace hG := by
    have hv' : Q (fderiv ℂ f 0 X) = 0 :=
      (DFunLike.congr_fun (Q.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).fderiv X).symm.trans hX
    obtain ⟨c, hc⟩ := (hQ _).mp hv'
    have hv : HasDerivAt (fun t : ℝ => t • X) X 0 := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const X
    have hd : HasDerivAt (fun t : ℝ => f (t • X)) (fderiv ℂ f 0 X) 0 :=
      (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hv (by simp)
    rw [← hc] at hd
    exact (D.mem_lieSpace_iff hG X).mpr ⟨c, hasDerivAt_pi.mp hd⟩
  have he := eventually_mem_of_equations (lieSpace hG) ((Q.analyticAt _).comp hf)
    (fun X hX => hz X (hG.exp_mem hX)) hk
  exact he.mono fun X h => ⟨fun hX => h (hz X hX), hG.exp_mem⟩

/-- Near the identity there are holomorphic coordinates with values
in the Lie space, inverse to its exponential on both sides. -/
theorem exists_exp_chart :
    ∃ L : Mat r → lieSpace hG, AnalyticAt ℂ L 1 ∧ L 1 = 0 ∧
      (∀ᶠ T in 𝓝 1, T ∈ G → exp (L T : Mat r) = T) ∧
      ∀ᶠ X : lieSpace hG in 𝓝 0, L (exp X.val) = X := by
  let I := ContinuousLinearEquiv.refl ℂ (Mat r)
  have hd : HasStrictFDerivAt exp I.toContinuousLinearMap 0 := by
    have he : fderiv ℂ exp 0 = I.toContinuousLinearMap := hasFDerivAt_exp_zero.fderiv
    rw [← he]
    exact (exp_analytic _).hasStrictFDerivAt
  let K := hd.localInverse exp I 0
  have ha : AnalyticAt ℂ K 1 := by
    rw [← exp_zero (𝔸 := Mat r)]
    exact (hd.toOpenPartialHomeomorph exp).analyticAt_symm' hd.mem_toOpenPartialHomeomorph_source
      (exp_analytic _) hd.hasFDerivAt.fderiv
  have h₀ : K 1 = 0 := by simpa only [exp_zero] using hd.localInverse_apply_image
  obtain ⟨N, hN⟩ := (lieSpace hG).exists_isCompl
  let P := LinearMap.toContinuousLinearMap ((lieSpace hG).projectionOnto N hN)
  have hP (x : lieSpace hG) : P x.val = x := Submodule.projectionOnto_apply_left hN x
  refine ⟨P ∘ K, (P.analyticAt _).comp ha, by simp only [Function.comp_apply, h₀, map_zero], ?_, ?_⟩
  · have ht : Tendsto K (𝓝 1) (𝓝 0) := h₀ ▸ ha.continuousAt.tendsto
    have he : ∀ᶠ T in 𝓝 1, exp (K T) = T := by simpa only [exp_zero] using hd.eventually_right_inverse
    filter_upwards [he, ht.eventually hG.eventually_mem_lie_of_exp] with T he hm hT
    have hx : K T ∈ lieSpace hG := hm.mp (he.symm ▸ hT)
    have h : (P (K T)).val = K T := congrArg Subtype.val (hP ⟨K T, hx⟩)
    change exp (P (K T)).val = T
    rwa [h]
  · have ht : Tendsto (fun X : lieSpace hG => X.val) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto 0
    filter_upwards [ht.eventually hd.eventually_left_inverse] with X hX
    exact (congrArg P hX).trans (hP X)

theorem exists_local_exp :
    ∃ L : Mat r → lieSpace hG, AnalyticAt ℂ L 1 ∧ L 1 = 0 ∧
      ∀ᶠ T in 𝓝 1, T ∈ G → exp (L T : Mat r) = T := by
  obtain ⟨L, ha, h₀, he, _⟩ := hG.exists_exp_chart
  exact ⟨L, ha, h₀, he⟩

/-- Every neighborhood of zero in the Lie space maps onto a
neighborhood of the identity within the group. -/
theorem eventually_exp {U : Set (lieSpace hG)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ T in 𝓝 (1 : Mat r), T ∈ G → ∃ X ∈ U, exp (X : Mat r) = T := by
  obtain ⟨L, ha, h₀, he⟩ := hG.exists_local_exp
  have ht : Tendsto L (𝓝 1) (𝓝 0) := h₀ ▸ ha.continuousAt.tendsto
  filter_upwards [he, ht hU] with T he hL hT
  exact ⟨L T, hL, he hT⟩

end ZilberPink.Coordinates.RationalGroup
