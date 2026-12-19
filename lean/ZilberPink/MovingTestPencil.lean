import ZilberPink.ACUTransverse

/-!
# Logarithmic horizontality in a common marking

This is the argument of `ACURotation` and `ACUTransverse`
for a horizontal pencil with specified logarithm. It
allows an independently chosen transverse parameter.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open HodgeMinors PuncturedLine Filter Matrix NormedSpace Set
open scoped Topology

noncomputable section

variable {d : ℕ}

open scoped Matrix.Norms.Elementwise in
structure LogPencil (w : ℤ) (a : Fin d → ℤ) (Q : Matrix (Fin d) (Fin d) ℚ) where
  N : Mat d
  nilp : IsNilpotent N
  A : ℂ → Mat d
  analytic : AnalyticAt ℂ A 0
  det : (A 0).det ≠ 0
  H : ℂ → Mat d
  shift : Shift w a Q H (exp N)
  branches : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
    ∀ i, step a (phase N z * A t) i = step a (H z) i

namespace LogPencil

variable {w : ℤ} {a : Fin d → ℤ} {Q : Matrix (Fin d) (Fin d) ℚ} (D : LogPencil w a Q)

def frame (t z : ℂ) : Mat d := phase D.N z * D.A t

open scoped Matrix.Norms.Frobenius in
private theorem tangent_phase (N : Mat d) : tangent (fun s : Vec 1 => phase N (s 0)) 1 = N := by
  let L : Vec 1 →L[ℂ] Mat d := (ContinuousLinearMap.proj 0).smulRight N
  have h := DFunLike.congr_fun (RationalGroup.tangentMap_exp_linear L) 1
  change tangent (fun s : Vec 1 => phase N (s 0)) 1 = (1 : ℂ) • N at h
  simpa only [one_smul] using h

open scoped Matrix.Norms.Elementwise

def rotated (t : ℂ) (s : Vec 1) : Mat d :=
  phase D.N (s 0) * D.A (t * Complex.exp (turn * s 0))

@[simp] theorem rotated_zero (t : ℂ) : D.rotated t 0 = D.A t := by simp [rotated,phase]

theorem frame_add (t z : ℂ) (s : Vec 1) (he : Complex.exp (turn*z) = t) :
    D.frame (Complex.exp (turn*(z+s 0))) (z+s 0) = phase D.N z * D.rotated t s := by
  simp only [frame,mul_add,Complex.exp_add,he,phase_add,mul_assoc,rotated]

theorem rotated_analytic : AnalyticAt ℂ (fun u : ℂ × Vec 1 => D.rotated u.1 u.2) 0 := by
  have ha : AnalyticAt ℂ (fun u : ℂ × Vec 1 => u.2 0) 0 := analyticAt_pi_iff.mp analyticAt_snd 0
  have hg : AnalyticAt ℂ (fun u : ℂ × Vec 1 => u.1 * Complex.exp (turn * u.2 0)) 0 :=
    analyticAt_fst.mul ((analyticAt_const.mul ha).cexp)
  have h₁ := (phase_analytic D.nilp _).comp ha
  have h₂ := D.analytic.comp_of_eq hg (by simp)
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h₁ i) k).mul
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h₂ k) j)

theorem tangent_rotated_zero : tangent (D.rotated 0) 1 = D.N * D.A 0 := by
  let P := fun s : Vec 1 => phase D.N (s 0)
  have hp : AnalyticAt ℂ P 0 := (phase_analytic D.nilp _).comp (analyticAt_pi_iff.mp analyticAt_id 0)
  have hP (i j) := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hp i) j
  have he : D.rotated 0 = fun s => P s * D.A 0 := funext fun _ => by simp [rotated,P]
  rw [he,tangent_mul_frame (A := P) (B := fun _ => D.A 0) hP (fun _ _ => analyticAt_const)]
  have hz : tangent (fun _ : Vec 1 => D.A 0) 1 = 0 := by ext; simp [tangent]
  rw [hz,mul_zero,zero_add,show tangent P 1 = D.N from tangent_phase D.N]

private theorem analytic_partial {g : ℂ × Vec 1 → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun t => fderiv ℂ (fun s : Vec 1 => g (t,s)) 0 1) 0 := by
  let L : (ℂ × Vec 1 →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,1)
  have ha : AnalyticAt ℂ (fun t : ℂ => (t,(0 : Vec 1))) 0 := analyticAt_id.prod analyticAt_const
  have h : AnalyticAt ℂ (fun t => L (fderiv ℂ g (t,0))) 0 :=
    (L.analyticAt _).comp (hg.fderiv.comp_of_eq ha rfl)
  apply h.congr
  filter_upwards [ha.continuousAt.tendsto.eventually hg.eventually_analyticAt] with t ht
  let q := fun s : Vec 1 => (t,s)
  have hq : HasFDerivAt q (ContinuousLinearMap.inr ℂ ℂ (Vec 1)) 0 :=
    (hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)
  change _ = fderiv ℂ (g ∘ q) 0 1
  rw [(ht.differentiableAt.hasFDerivAt.comp 0 hq).fderiv]
  rfl

def logTangent (t : ℂ) := (D.A t)⁻¹ * tangent (D.rotated t) 1

theorem analytic_logTangent : AnalyticAt ℂ D.logTangent 0 := by
  have h := D.rotated_analytic
  have ha := (analytic_inv_frame_at D.det).comp D.analytic
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) k).mul
    (analytic_partial (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h k) j))

theorem horizontal_rotated :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), HorizontalFrame a (D.rotated t) (D.rotated t) := by
  have ht : Tendsto (fun t : ℂ => (t,(0 : Vec 1))) (𝓝 0) (𝓝 0) := continuousAt_id.prodMk continuousAt_const
  have hbranch := (eventually_nhdsWithin_iff.mp D.branches).eventually_nhds
  filter_upwards [self_mem_nhdsWithin,logCoord_im.eventually (eventually_gt_atTop 0),
    hbranch.filter_mono nhdsWithin_le_nhds,
    (D.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne D.det)).filter_mono nhdsWithin_le_nhds,
    (ht.eventually D.rotated_analytic.eventually_analyticAt).filter_mono nhdsWithin_le_nhds] with t ht hz hb hm ha
  let z := logCoord t
  have he : Complex.exp (turn*z) = t := exp_turn_logCoord ht
  have hf : AnalyticAt ℂ (D.rotated t) 0 := ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hdet : ∀ᶠ s in 𝓝 0, (D.rotated t s).det ≠ 0 :=
    (hf.continuousAt.tendsto.eventually ((show Continuous (fun B : Mat d => B.det) by fun_prop).continuousAt.eventually_ne
      (show (D.rotated t 0).det ≠ 0 by rw [rotated_zero]; exact hm)))
  have ht' : Tendsto (fun s : Vec 1 => Complex.exp (turn * center z s)) (𝓝 0) (𝓝 t) := by
    simpa only [center_zero,he] using
      (show ContinuousAt (fun s : Vec 1 => Complex.exp (turn * center z s)) 0 from
        ((analyticAt_const.mul (analytic_center z)).cexp).continuousAt).tendsto
  have hh : ∀ᶠ s in 𝓝 0, ∀ l,
      (phase D.N (-z)).mulVec '' step a ((D.H ∘ center z) s) l = step a (D.rotated t s) l := by
    filter_upwards [ht'.eventually hb] with s hs l
    have hr := hs (Complex.exp_ne_zero _) (center z s) rfl l
    change step a (D.frame (Complex.exp (turn*(z+s 0))) (z+s 0)) l = _ at hr
    rw [D.frame_add t z s he] at hr
    rw [Function.comp_apply,← hr,step,← columnSpace_mul,← mul_assoc,phase_neg_mul,one_mul]
    rfl
  obtain ⟨F,hF⟩ := (D.shift.horizontal z hz).2
  exact (hF.of_change _ (phase_det D.N (-z)) hh).change_frame
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i) j)
    (hdet.mono fun _ h => ⟨h,fun _ => rfl⟩)

theorem lowers (p : ℤ) :
    MapsTo D.N.mulVec (step a (D.A 0) p) (step a (D.A 0) (p-1)) := by
  have hm : D.N ∈ endFiltration a (D.A 0) (-1) := by
    apply (mem_endFiltration_iff D.det _ _).mpr
    intro i j hij
    have ha := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp D.analytic_logTangent i) j
    have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), D.logTangent t i j = 0 := by
      filter_upwards [D.horizontal_rotated] with t ht
      have he := (mem_step_iff a _ (isUnit_iff_ne_zero.mpr ht.flags.self_of_nhds.1) _ _).mp
        (ht.horizontal 1 j) i (by omega)
      change ((D.rotated t 0)⁻¹ * tangent (D.rotated t) 1) i j = 0 at he
      rwa [D.rotated_zero] at he
    have h₀ : D.logTangent 0 i j = 0 :=
      isClosed_singleton.mem_of_tendsto (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
    change ((D.A 0)⁻¹ * D.N * D.A 0) i j = 0
    simpa only [logTangent,tangent_rotated_zero,mul_assoc] using h₀
  simpa only [sub_eq_add_neg] using hm p


end LogPencil
end
end ZilberPink.Coordinates.WeightEstimate
