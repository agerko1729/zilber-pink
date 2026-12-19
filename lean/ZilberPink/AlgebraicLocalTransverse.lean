import ZilberPink.AlgebraicLocalFiber
import ZilberPink.AlgebraicLocalTwistSpan
import ZilberPink.ConeHypersurface
import ZilberPink.RegularGerm

/-!
# A finite normalization transverse at the specified point

A high power of each centered normalization coordinate has zero
derivative. Add a linear function given by the derivative of the
holomorphic recovery map. On the local parameters the differential
of the new finite projection is the identity.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial
noncomputable section

variable {n : ℕ}
open ComplexGerms Set Filter
open scoped Topology
variable {d : ℕ} (P : Spec n) {x : Vec n} (hx : x ∈ locus P)

private theorem power_fderiv {F : Vec d → Vec d} (h : AnalyticAt ℂ F 0) (h₀ : F 0 = 0)
    {N : ℕ} (hN : 2 ≤ N) :
    fderiv ℂ (fun t i => F t i ^ N) 0 = 0 := by
  have ha : AnalyticAt ℂ (fun t i => F t i ^ N) 0 :=
    analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp h i).pow N
  apply ContinuousLinearMap.ext
  intro v
  funext i
  change fderiv ℂ (fun t i => F t i ^ N) 0 v i = 0
  rw [← show fderiv ℂ (fun t => F t i ^ N) 0 v = fderiv ℂ (fun t i => F t i ^ N) 0 v i from
    DFunLike.congr_fun (fderiv_apply ha.differentiableAt i) v]
  change fderiv ℂ ((fun t => F t i)^N) 0 v = 0
  rw [fderiv_pow _ (analyticAt_pi_iff.mp h i).differentiableAt]
  simp [h₀,show N - 1 ≠ 0 by omega]

theorem exists_transverse_normalization (hd : ringKrullDim (Local P hx) = d)
    (hr : RegularAt (locus P) x d) :
    ∃ g : Pol d →ₐ[ℂ] Coord P, Function.Injective g ∧ g.IsIntegral ∧
      ∃ U ∈ 𝓝 x, InjOn (readTuple P (g ∘ X)) (locus P ∩ U) := by
  classical
  obtain ⟨ψ,q,hψ,hq,hψ₀,hl,hr⟩ := hr
  let L := fderiv ℂ q x
  choose p hp using fun i : Fin d => Cone.linear_pullback L.toLinearMap (X i)
  obtain ⟨f,_,hf⟩ := exists_normalization_of_dim P hx hd
  obtain ⟨k,v,hv⟩ := spansOver_of_integral f hf
  let u := fun i => f (X i) - algebraMap ℂ (Coord P) (character P hx (f (X i)))
  have hc : SpansOver (aeval u) v := hv.center _
  obtain ⟨N,hN,hint⟩ := hc.high_powers (fun i => coordMap P (p i))
  let g : Pol d →ₐ[ℂ] Coord P := aeval (fun i => (aeval u (X i : Pol d))^N + coordMap P (p i))
  let R := readTuple P (g ∘ X)
  let H := R ∘ ψ
  let F := readTuple P u ∘ ψ
  have ha : AnalyticAt ℂ F 0 := (analytic_readTuple P u _).comp hψ
  have h₀ : F 0 = 0 := by
    funext i
    simp [F,readTuple,hψ₀,readCoord_eq P hx,u]
  have hh : AnalyticAt ℂ H 0 := (analytic_readTuple P _ _).comp hψ
  let W := fun t i => F t i ^ N
  have hw : AnalyticAt ℂ W 0 := analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp ha i).pow N
  have he : H =ᶠ[𝓝 0] fun t => W t + L (ψ t) := by
    filter_upwards [hl] with t ht
    funext i
    simp [H,R,readTuple,g,W,F,readCoord_eq P ht.1,hp]
  have hi : fderiv ℂ H 0 = ContinuousLinearMap.id ℂ (Vec d) := by
    have hqψ : q ∘ ψ =ᶠ[𝓝 0] id := hl.mono fun _ h => h.2
    rw [he.fderiv_eq]
    change fderiv ℂ (fun t => W t + (L ∘ ψ) t) 0 = _
    rw [fderiv_fun_add hw.differentiableAt (L.differentiableAt.comp _ hψ.differentiableAt),
      show fderiv ℂ W 0 = 0 from power_fderiv ha h₀ hN,zero_add]
    change fderiv ℂ (L ∘ ψ) 0 = _
    rw [fderiv_comp 0 L.differentiableAt hψ.differentiableAt,L.fderiv]
    have h := hqψ.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp 0 (hψ₀.symm ▸ hq.differentiableAt) hψ.differentiableAt,hψ₀,fderiv_id] at h
    exact h
  have hD : HasStrictFDerivAt H (ContinuousLinearEquiv.refl ℂ (Vec d)).toContinuousLinearMap 0 := by
    change HasStrictFDerivAt H (ContinuousLinearMap.id ℂ _) 0
    rw [← hi]
    exact hh.hasStrictFDerivAt
  have hi' : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro b hb
    by_contra hn
    apply frequently_eval_ne hn (H 0)
    rw [← hD.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr Function.surjective_id),eventually_map]
    filter_upwards [hl] with t ht
    have hv : (character P ht.1).comp g = aeval (H t) := by
      apply MvPolynomial.algHom_ext
      intro i
      exact (readCoord_eq P ht.1 (g (X i))).symm.trans (aeval_X (H t) i).symm
    change ¬ ¬ (aeval (H t)) b = 0
    rw [← hv,AlgHom.comp_apply,hb,map_zero]
    simp
  have hq₀ : q x = 0 := hψ₀ ▸ hl.self_of_nhds.2
  have hqt : Tendsto q (𝓝 x) (𝓝 0) := by rw [← hq₀]; exact hq.continuousAt
  refine ⟨g,hi',hint,_,hr.and (hqt.eventually hD.eventually_left_inverse),fun y hy z hz h => ?_⟩
  have hy' := hy.2.1 hy.1
  have hz' := hz.2.1 hz.1
  have he' : H (q y) = H (q z) := by simpa only [H,Function.comp_apply,hy',hz'] using h
  exact hy'.symm.trans ((congrArg ψ (hy.2.2.symm.trans ((congrArg _ he').trans hz.2.2))).trans hz')

theorem regularLocalRing_of_regularAt (hd : ringKrullDim (Local P hx) = d) (h : RegularAt (locus P) x d) :
    IsRegularLocalRing (Local P hx) := by
  obtain ⟨g,hi,hint,U,hU,hg⟩ := exists_transverse_normalization P hx hd h
  algebraize [g.toRingHom]
  letI : FaithfulSMul (Pol d) (Coord P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Algebra.IsIntegral (Pol d) (Coord P) := ⟨hint⟩
  exact (regular_iff_generators P hx hd).mpr ⟨_,generators_of_finite_projection P d hx hU hg⟩

end
end ZilberPink.PrimeChart
