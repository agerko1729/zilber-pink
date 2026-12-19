import ZilberPink.FlagSlice
import ZilberPink.RegularGerm
import ZilberPink.EAInverse

/-!
# Recovering parameters of an immersed flag family

The inverse function theorem in lowering coordinates gives
ambient analytic functions of a frame that recover the
parameters. They depend locally only on the flag.
-/

namespace ZilberPink.Coordinates.LowerGauge

open Filter Matrix Module Set
open scoped Topology Matrix.Norms.Elementwise

variable {r d k : ℕ} {B : Vec d → Mat r} {a : Fin r → ℤ}

private theorem exists_inverse {f : Vec d → Vec k} (hf : AnalyticAt ℂ f 0)
    (hr : finrank ℂ (fderiv ℂ f 0).toLinearMap.range = d) :
    ∃ g : Vec k → Vec d, AnalyticAt ℂ g (f 0) ∧ ∀ᶠ t in 𝓝 0, g (f t) = t := by
  let T := fderiv ℂ f 0
  have hi : T.toLinearMap.ker = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hd := T.toLinearMap.finrank_range_add_finrank_ker
    have he : finrank ℂ (Vec d) = d := by simp
    change finrank ℂ T.toLinearMap.range = d at hr
    omega
  let A := LinearMap.toContinuousLinearMap T.toLinearMap.leftInverse
  let J := A ∘ f
  let e := ContinuousLinearEquiv.refl ℂ (Vec d)
  have he : A.comp T = e.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => LinearMap.leftInverse_apply_of_inj hi v
  have hJ : AnalyticAt ℂ J 0 := (A.analyticAt _).comp hf
  have hd : HasStrictFDerivAt J e.toContinuousLinearMap 0 := by
    rw [← he]
    exact A.hasStrictFDerivAt.comp 0 hf.hasStrictFDerivAt
  let L := hd.localInverse J e 0
  have hL : AnalyticAt ℂ L (J 0) :=
    (hd.toOpenPartialHomeomorph J).analyticAt_symm' hd.mem_toOpenPartialHomeomorph_source
      hJ hd.hasFDerivAt.fderiv
  exact ⟨L ∘ A,hL.comp_of_eq (A.analyticAt (f 0)) rfl,hd.eventually_left_inverse⟩

theorem exists_flag_inverse (hb : AnalyticAt ℂ B 0) (hd : (B 0).det ≠ 0) (hr : flagRank a B = d) :
    ∃ g : Mat r → Vec d, AnalyticAt ℂ g (B 0) ∧ (∀ᶠ t in 𝓝 0, g (B t) = t) ∧
      ∃ U ∈ 𝓝 (B 0), ∀ C ∈ U, ∀ T ∈ U, (∀ p, step a C p = step a T p) → g C = g T := by
  let S := sliceCoordinates a (B 0)
  let R := fun C => (S C)⁻¹
  have hs : AnalyticAt ℂ S (B 0) := analytic_sliceCoordinates a hd
  have hS : ∀ᶠ C in 𝓝 (B 0), (S C).det ≠ 0 ∧ (∀ j k, a k ≤ a j → S C j k = (1 : Mat r) j k) ∧
      ∀ p, step a (B 0 * S C) p = step a C p := eventually_sliceCoordinates a hd
  have ha : AnalyticAt ℂ R (B 0) := (analytic_inv_frame_at hS.self_of_nhds.1).comp hs
  let P := pack ∘ R
  have hp : AnalyticAt ℂ P (B 0) := analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  have hm := hb.continuousAt.tendsto.eventually hS
  have hR : ∀ᶠ t in 𝓝 0, (R (B t)).det ≠ 0 ∧ ∀ i j, a j ≤ a i → R (B t) i j = (1 : Mat r) i j :=
    hm.mono fun t h => ⟨((S (B t)).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h.1)).ne_zero,
      inv_lower h.1 h.2.1⟩
  have he : ∀ᶠ t in 𝓝 0, ∀ p, step a (B 0 * (R (B t))⁻¹) p = step a (B t) p := by
    filter_upwards [hm] with t h
    simpa only [R,(S (B t)).nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr h.1)] using h.2.2
  have hf : finrank ℂ (fderiv ℂ (P ∘ B) 0).toLinearMap.range = d :=
    (rank_eq_flagRank (R := R ∘ B) hd (hp.comp hb) hR
      (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hb i) j) hd he).trans hr
  obtain ⟨g,hg,hg'⟩ := exists_inverse (hp.comp hb) hf
  refine ⟨g ∘ P,hg.comp_of_eq hp rfl,hg',_,hS,fun C hC T hT he => ?_⟩
  have h := eq_of_lower_step_eq hd hC.1 hT.1 hC.2.1 hT.2.1
    (fun p => (hC.2.2 p).trans ((he p).trans (hT.2.2 p).symm))
  exact congrArg (fun A : Mat r => g (pack A⁻¹)) h

end ZilberPink.Coordinates.LowerGauge
