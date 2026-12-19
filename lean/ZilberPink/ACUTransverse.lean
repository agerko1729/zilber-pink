import ZilberPink.ACURotation
import ZilberPink.MTFiltration
import ZilberPink.ShiftFrame

/-!
# Horizontality of the limiting logarithmic filtration

After removing the constant marking at each parameter, the
logarithmic derivative is analytic in the disk coordinate.
The entries forbidden by Griffiths transversality vanish
therefore also at zero.
-/

namespace ZilberPink.Coordinates.Variation.LogDisk

open HodgeMinors PuncturedLine WeightEstimate Filter Matrix Set
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    {D : V.LogDisk p r f x T} {H : ℂ → Mat d}

theorem Lift.horizontal_rotated (h : D.Lift H) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), HorizontalFrame V.label (D.rotated t) (D.rotated t) := by
  have ht : Tendsto (fun t : ℂ => (t,(0 : Vec 1))) (𝓝 0) (𝓝 0) := continuousAt_id.prodMk continuousAt_const
  have hbranch := (eventually_nhdsWithin_iff.mp h.branches).eventually_nhds
  filter_upwards [self_mem_nhdsWithin,logCoord_im.eventually (eventually_gt_atTop 0),
    hbranch.filter_mono nhdsWithin_le_nhds,D.marked,
    (ht.eventually D.rotated_analytic.eventually_analyticAt).filter_mono nhdsWithin_le_nhds] with t ht hz hb hm ha
  let z := logCoord t
  have he : Complex.exp (turn*z) = t := exp_turn_logCoord ht
  have hf : AnalyticAt ℂ (D.rotated t) 0 := ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hdet : ∀ᶠ s in 𝓝 0, (D.rotated t s).det ≠ 0 :=
    (hf.continuousAt.tendsto.eventually ((show Continuous (fun B : Mat d => B.det) by fun_prop).continuousAt.eventually_ne
      (show (D.rotated t 0).det ≠ 0 by rw [rotated_zero]; exact hm.1)))
  have ht' : Tendsto (fun s : Vec 1 => Complex.exp (turn * center z s)) (𝓝 0) (𝓝 t) := by
    simpa only [center_zero,he] using
      (show ContinuousAt (fun s : Vec 1 => Complex.exp (turn * center z s)) 0 from
        ((analyticAt_const.mul (analytic_center z)).cexp).continuousAt).tendsto
  have hh : ∀ᶠ s in 𝓝 0, ∀ l,
      (phase D.N (-z)).mulVec '' step V.label ((H ∘ center z) s) l = step V.label (D.rotated t s) l := by
    filter_upwards [ht'.eventually hb] with s hs l
    have hr := hs (Complex.exp_ne_zero _) (center z s) rfl l
    change step V.label (D.frame (Complex.exp (turn*(z+s 0))) (z+s 0)) l = _ at hr
    rw [D.frame_add t z s he] at hr
    rw [Function.comp_apply,← hr,step,← columnSpace_mul,← mul_assoc,phase_neg_mul,one_mul]
    rfl
  obtain ⟨F,hF⟩ := (h.shift.horizontal z hz).2
  exact (hF.of_change _ (phase_det D.N (-z)) hh).change_frame
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i) j)
    (hdet.mono fun _ h => ⟨h,fun _ => rfl⟩)

theorem Lift.lowers (h : D.Lift H) (p : ℤ) :
    MapsTo D.N.mulVec (step V.label (D.A 0) p) (step V.label (D.A 0) (p-1)) := by
  have hm : D.N ∈ endFiltration V.label (D.A 0) (-1) := by
    apply (mem_endFiltration_iff D.det _ _).mpr
    intro i j hij
    have ha := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp D.analytic_logTangent i) j
    have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), D.logTangent t i j = 0 := by
      filter_upwards [h.horizontal_rotated] with t ht
      have he := (mem_step_iff V.label _ (isUnit_iff_ne_zero.mpr ht.flags.self_of_nhds.1) _ _).mp
        (ht.horizontal 1 j) i (by omega)
      change ((D.rotated t 0)⁻¹ * tangent (D.rotated t) 1) i j = 0 at he
      rwa [D.rotated_zero] at he
    have h₀ : D.logTangent 0 i j = 0 :=
      isClosed_singleton.mem_of_tendsto (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
    change ((D.A 0)⁻¹ * D.N * D.A 0) i j = 0
    simpa only [logTangent,tangent_rotated_zero,mul_assoc] using h₀
  simpa only [sub_eq_add_neg] using hm p

end ZilberPink.Coordinates.Variation.LogDisk
