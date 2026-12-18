import ZilberPink.HolomorphicRetraction
import ZilberPink.LocalLieExp
import ZilberPink.RealGroupOrbit
import ZilberPink.SliceRank
import ZilberPink.SliceTransition

/-!
# Regularity of the real orbit in flag coordinates

A local holomorphic retraction onto a lowering slice comes
from exponential coordinates on the group. Its dimension
is the maximum rank of the orbit germs through the center.
-/

namespace ZilberPink.Coordinates.RationalGroup

open ComplexGerms Filter Module
open scoped Topology

variable {r : ℕ} {G : Set (Mat r)} {a : Fin r → ℤ} {B C : Mat r}
    {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hG : RationalGroup G) (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)

include hG hB hT in
open scoped Matrix.Norms.Frobenius in
private theorem exists_orbit_frame {d : ℕ} (P : Vec d →ₗ[ℂ] Mat r) {x : Vec d} (hx : P x = 1) :
    ∃ F : Vec d → Mat r, F x = B ∧ (∀ i j, AnalyticAt ℂ (fun t => F t i j) x) ∧
      ∀ᶠ t in 𝓝 x, F t ∈ orbitFrames a (realIdentityGroup G) B ∧ (P t ∈ G → F t = P t * B) := by
  obtain ⟨L, ha, h₀, he⟩ := hG.exists_local_exp
  let f := L ∘ P
  have hp : AnalyticAt ℂ P x := (LinearMap.toContinuousLinearMap P).analyticAt x
  have hf : AnalyticAt ℂ f x := ha.comp_of_eq hp hx
  have hf₀ : f x = 0 := (congrArg L hx).trans h₀
  let F := fun t => NormedSpace.exp (f t).val * B
  have hF : AnalyticAt ℂ F x :=
    ((NormedSpace.exp_analytic _).comp (((lieSpace hG).subtypeL.analyticAt _).comp hf)).fun_mul analyticAt_const
  refine ⟨F, by simp [F, hf₀], fun i j => ?_, ?_⟩
  · exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp hF
  · have ht : Tendsto f (𝓝 x) (𝓝 0) := hf₀ ▸ hf.continuousAt.tendsto
    have ht' : Tendsto P (𝓝 x) (𝓝 1) := hx ▸ hp.continuousAt.tendsto
    filter_upwards [ht.eventually (hG.eventually_exp_real_orbit hB hT), ht'.eventually he] with t hm he
    exact ⟨hm, fun hg => congrArg (· * B) (he hg)⟩

open scoped Matrix.Norms.Elementwise

include hG hB hT in
private theorem exists_regularAt_orbit :
    ∃ k, RegularAt (flagSlice a (orbitFrames a (realIdentityGroup G) B) B) 1 k := by
  let S := flagSlice a (orbitFrames a (realIdentityGroup G) B) B
  have h₁ : 1 ∈ S := ⟨by simp, fun _ _ _ => rfl, by rw [mul_one]; exact hG.mem_real_orbit_self hB.basis⟩
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  let e := (finBasis ℂ (Mat r)).equivFun.toContinuousLinearEquiv
  let P := (sandwich B B⁻¹).comp e.symm.toLinearEquiv.toLinearMap
  have hP (R : Mat r) : P (e R) = B * R * B⁻¹ := congrArg (sandwich B B⁻¹) (e.symm_apply_apply R)
  have hP₀ : P (e 1) = 1 := by rw [hP, mul_one, B.mul_nonsing_inv hu]
  obtain ⟨F, hF, ha, hm⟩ := hG.exists_orbit_frame hB hT P hP₀
  let f := F ∘ e
  have hf : AnalyticAt ℂ f 1 := (AnalyticAt.pi fun i => AnalyticAt.pi (ha i)).comp (e.analyticAt 1)
  let g := LowerGauge.sliceCoordinates a B ∘ f
  have hg : AnalyticAt ℂ g 1 := (LowerGauge.analytic_sliceCoordinates a hB.basis).comp_of_eq hf hF
  refine exists_regularAt_of_retraction h₁ hg ?_
  have ht : Tendsto f (𝓝 1) (𝓝 B) := by simpa only [show f 1 = B from hF] using hf.continuousAt.tendsto
  filter_upwards [(e.continuous.tendsto 1).eventually hm,
    ht.eventually (LowerGauge.eventually_sliceCoordinates a hB.basis)] with R hm hr
  obtain ⟨hd, hl, he⟩ := hr
  have hd' : (B * g R).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hB.basis hd
  obtain ⟨_, T, hT', hsteps⟩ := hm.1
  refine ⟨⟨hd, hl, hd', T, hT', fun p => (he p).trans (hsteps p)⟩, ?_⟩
  rintro ⟨hR, hlow, _, A, hA, hh⟩
  have hv := isUnit_iff_ne_zero.mpr hR
  have hmem : P (e R) ∈ G := by
    have h := hG.lower_gauge_mem_of_orbit hB hT (R.isUnit_nonsing_inv_det hv).ne_zero
      (LowerGauge.inv_lower hR hlow) (realIdentityGroup_subset hA)
      (by rwa [R.nonsing_inv_nonsing_inv hv])
    have hi := hG.inv_mem h
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, B.nonsing_inv_nonsing_inv hu,
      R.nonsing_inv_nonsing_inv hv, ← mul_assoc, ← hP] at hi
    exact hi
  have hFR : f R = B * R := by
    change F (e R) = _
    rw [hm.2 hmem, hP, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  exact LowerGauge.eq_of_lower_step_eq hB.basis hd hR hl hlow fun p => (he p).trans (congrArg (step a · p) hFR)

include hG hB hT in
/-- At the polarized splitting, the lowering slice of the real
orbit is smooth of the intrinsic Lie flag rank. -/
theorem regularAt_realOrbit :
    RegularAt (flagSlice a (orbitFrames a (realIdentityGroup G) B) B) 1
      (Filtered.rank (parabolicSpace a B) (lieSpace hG)).toNat := by
  let S := flagSlice a (orbitFrames a (realIdentityGroup G) B) B
  obtain ⟨k, hk⟩ := hG.exists_regularAt_orbit hB hT
  obtain ⟨ψ, q, ha, hq, h₀, hm, he⟩ := show RegularAt S 1 k from hk
  have hq₀ : q 1 = 0 := by simpa only [h₀] using hm.self_of_nhds.2
  have hψ : finrank ℂ (fderiv ℂ ψ 0).toLinearMap.range = k := by
    have h : q ∘ ψ =ᶠ[𝓝 0] id := hm.mono fun _ ht => ht.2
    have hi : Function.Injective (fderiv ℂ (q ∘ ψ) 0) := by
      rw [h.fderiv_eq, fderiv_id]
      exact Function.injective_id
    rw [fderiv_comp 0 (h₀.symm ▸ hq.differentiableAt) ha.differentiableAt] at hi
    have hj : Function.Injective (fderiv ℂ ψ 0).toLinearMap :=
      fun _ _ h => hi (congrArg (fderiv ℂ q (ψ 0)) h)
    simpa only [Vec, finrank_pi, Fintype.card_fin] using LinearMap.finrank_range_of_inj hj
  have hle : (k : ℤ) ≤ Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
    have hr := LowerGauge.rank_slice hB.basis ha (hm.mono fun _ h => ⟨h.1.1, h.1.2.1⟩)
    rw [hψ] at hr
    apply (hG.realOrbitRank_isGreatest hB hT).2
    refine ⟨k, fun t => B * ψ t, ?_, hm.mono (fun _ h => h.1.2.2), by rw [← hr]⟩
    exact analytic_mul_frame (A := fun _ => B) (fun _ _ => analyticAt_const)
      (fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i))
  obtain ⟨d, F, hdim, hF₀, hF, hFm, hFi⟩ := hG.exists_immersed_real_orbit_germ hB hT
  have hFa : AnalyticAt ℂ F 0 := AnalyticAt.pi fun i => AnalyticAt.pi (hF i)
  have hFt : Tendsto F (𝓝 0) (𝓝 B) := hF₀ ▸ hFa.continuousAt.tendsto
  let R := LowerGauge.sliceCoordinates a B ∘ F
  have hR : AnalyticAt ℂ R 0 := (LowerGauge.analytic_sliceCoordinates a hB.basis).comp_of_eq hFa hF₀
  have hr₀ : R 0 = 1 := by simp only [R, Function.comp_apply, hF₀, LowerGauge.sliceCoordinates_self a hB.basis]
  have hr : ∀ᶠ t in 𝓝 0, R t ∈ S ∧ ∀ p, step a (B * R t) p = step a (F t) p := by
    filter_upwards [hFt.eventually (LowerGauge.eventually_sliceCoordinates a hB.basis), hFm] with t ht hf
    obtain ⟨_, T, ht', hh⟩ := hf
    have hd : (B * R t).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hB.basis ht.1
    exact ⟨⟨ht.1, ht.2.1, hd, T, ht', fun p => (ht.2.2 p).trans (hh p)⟩, ht.2.2⟩
  have hdimR : finrank ℂ (fderiv ℂ R 0).toLinearMap.range = d := by
    have hA := analytic_mul_frame (A := fun _ => B) (fun _ _ => analyticAt_const)
      (fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hR i))
    have hd := hr.self_of_nhds.1.2.2.1
    have hd' := hFm.self_of_nhds.1
    rw [LowerGauge.rank_slice hB.basis hR (hr.mono fun _ h => ⟨h.1.1, h.1.2.1⟩),
      flagRank_eq_of_flagKernel_eq hd hd' (flagKernel_eq hA hd hF hd' (hr.mono fun _ h => h.2))]
    simpa only [flagRank, Vec, finrank_pi, Fintype.card_fin] using LinearMap.finrank_range_of_inj hFi
  have hdk : d ≤ k := by
    have ht : Tendsto R (𝓝 0) (𝓝 1) := hr₀ ▸ hR.continuousAt.tendsto
    have hh : ψ ∘ (q ∘ R) =ᶠ[𝓝 0] R := (hr.and (ht.eventually he)).mono fun _ h => h.2 h.1.1
    have hz : (q ∘ R) 0 = 0 := (congrArg q hr₀).trans hq₀
    have hlin : HasFDerivAt ψ (fderiv ℂ ψ 0) ((q ∘ R) 0) := by
      rw [hz]
      exact ha.differentiableAt.hasFDerivAt
    have hder : fderiv ℂ R 0 = (fderiv ℂ ψ 0).comp (fderiv ℂ (q ∘ R) 0) :=
      ((hlin.comp 0 (hq.comp_of_eq hR hr₀).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hh.symm).fderiv
    have hsub : (fderiv ℂ R 0).toLinearMap.range ≤ (fderiv ℂ ψ 0).toLinearMap.range := by
      rw [hder]
      exact LinearMap.range_comp_le_range _ _
    simpa only [hdimR, hψ] using Submodule.finrank_mono hsub
  have h : (Filtered.rank (parabolicSpace a B) (lieSpace hG)).toNat = k := by omega
  rwa [h]

include hG in
private theorem mul_mem_real_orbit {U A : Mat r} (hu : U ∈ realIdentityGroup G)
    (ha : A ∈ orbitFrames a (realIdentityGroup G) B) : U * A ∈ orbitFrames a (realIdentityGroup G) B := by
  obtain ⟨ha, T, ht, hh⟩ := ha
  refine ⟨?_, U * T, hG.mul_mem_realIdentityGroup hu ht, fun p => ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero (hG.det_ne (realIdentityGroup_subset hu)) ha
  · rw [mul_assoc, step_mul_congr U (hh p)]

include hG hB hT in
/-- Every invertible frame displaying a flag of the real orbit
has a regular orbit slice of the same dimension. -/
theorem regularAt_realOrbit_of_mem (hC : C ∈ orbitFrames a (realIdentityGroup G) B) :
    RegularAt (flagSlice a (orbitFrames a (realIdentityGroup G) B) C) 1
      (Filtered.rank (parabolicSpace a B) (lieSpace hG)).toNat := by
  obtain ⟨hd, T, ht, he⟩ := hC
  let O := orbitFrames a (realIdentityGroup G) B
  have hu := isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset ht))
  have htb : (T * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hu.ne_zero hB.basis
  have hh : flagSlice a O (T * B) = flagSlice a O B := by
    ext R
    constructor
    · rintro ⟨hR, hr, hm⟩
      refine ⟨hR, hr, ?_⟩
      have h := hG.mul_mem_real_orbit (hG.inv_mem_realIdentityGroup ht) hm
      rwa [← mul_assoc, ← mul_assoc, T.nonsing_inv_mul hu, one_mul] at h
    · rintro ⟨hR, hr, hm⟩
      refine ⟨hR, hr, ?_⟩
      rw [mul_assoc]
      exact hG.mul_mem_real_orbit ht hm
  have hi (Z : Set (Vec r)) : (1 : RationalChange r).l.mulVec '' Z = Z := by
    rw [RationalChange.one_l, show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, Set.image_id]
  have heq : flagClass a ⊥ ⟨T * B, htb⟩ = flagClass a ⊥ ⟨C, hd⟩ :=
    (flagClass_eq_iff _ _ _ _).mpr ⟨1, Subgroup.one_mem _, fun p => (he p).trans (hi _).symm⟩
  have hS (A F : InvertibleFrame r) (h : flagClass a ⊥ A = flagClass a ⊥ F) (hm : A.val ∈ O) :
      F.val ∈ O := by
    obtain ⟨e, he, h⟩ := (flagClass_eq_iff _ _ _ _).mp h
    rw [Subgroup.mem_bot.mp he] at h
    obtain ⟨_, U, hU, hf⟩ := hm
    exact ⟨F.property, U, hU, fun p => ((h p).trans (hi _)).trans (hf p)⟩
  apply (LowerGauge.biholomorphicAt_flagSlice hS htb hd heq).regularAt
  rw [hh]
  exact hG.regularAt_realOrbit hB hT

end ZilberPink.Coordinates.RationalGroup
