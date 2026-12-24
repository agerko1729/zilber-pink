import ZilberPink.GlobalCounts.Disk
import ZilberPink.GlobalCounts.Incidence
import ZilberPink.GlobalCounts.Strips

/-!
# Independent exponential relations and the remaining offsets

Subtract the free logarithms from the local branches through the
center. Each integer relation forces its linear combination of these
offsets to vanish. The kernel of the relation matrix has codimension
equal to its rational rank, so the source defect inequality forces
the base germ to be constant in the range required by the count.
-/

namespace ZilberPink.Coordinates.ManyDisk
open Matrix JointCusp HodgeMinors EndHodge Filter Set HorizontalDimension GradeProjection Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {A : ModelObj} {d r l q k p : ℕ} {V : Variation A.M r} {f : Disk k d → A.X}
  {g : Vec l → Sample k d r}

private theorem exp_sum (v : Vec k) (c : Fin k → ℤ) :
    Complex.exp (turn * ∑ i, (c i : ℂ) * v i) = ∏ i, down v i ^ c i := by
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.exp_int_mul]
  rfl

private theorem equation_log {a u : Vec k} (c : Fin k → ℤ) (he : MultiLog.Equation c (down a) u) :
    Complex.exp (turn * ∑ i, (c i : ℂ) * (a i - logValue u i)) = 1 := by
  have hz : turn * ∑ i, (c i : ℂ) * logValue u i = ∑ i, (c i : ℂ) * (u i)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, logValue, mul_div_cancel₀ _ turn_ne]
  simp only [mul_sub, Finset.sum_sub_distrib, hz, Complex.exp_sub]
  rw [exp_sum, ← he, div_self (Complex.exp_ne_zero _)]

private theorem near_exp_one : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.exp z = 1 → z = 0 := by
  have ht : Tendsto Complex.im (𝓝 0) (𝓝 0) := Complex.continuous_im.tendsto _
  filter_upwards [ht.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)] with z hz he
  rw [← Complex.log_exp hz.1 hz.2.le, he, Complex.log_one]

/-- Exponential relations between the punctures and reciprocal logarithms
become linear equations on offsets, since these vanish at the center. -/
theorem offset_space {a u : Vec l → Vec k} {s : Vec l → Vec k}
    (hs : ContinuousAt s 0) (hs₀ : s 0 = 0) (he : ∀ t, s t = a t - logValue (u t))
    (c : Fin p → Fin k → ℤ) (hi : LinearIndependent ℚ (fun i j => (c i j : ℚ)))
    (h : ∀ᶠ t in 𝓝 0, ∀ i, MultiLog.Equation (c i) (down (a t)) (u t)) :
    ∃ U : Submodule ℂ (Vec k), p + finrank ℂ U = k ∧ ∀ᶠ t in 𝓝 0, s t ∈ U := by
  let C : Matrix (Fin p) (Fin k) ℂ := fun i j => (c i j : ℂ)
  have hl : LinearIndependent ℂ C.row := by
    have h' := (linearIndependent_algebraMap_comp_iff (S := ℂ)).mpr hi
    simpa only [Matrix.row, C, Function.comp_def, map_intCast] using h'
  have hr : finrank ℂ C.mulVecLin.range = p := by
    change C.rank = p
    simpa using hl.rank_matrix
  have hd := C.mulVecLin.finrank_range_add_finrank_ker
  refine ⟨C.mulVecLin.ker, by simpa only [hr, finrank_pi, Fintype.card_fin] using hd, ?_⟩
  have hu : ∀ᶠ t in 𝓝 0, ∀ i, C.mulVec (s t) i = 0 := by
    refine eventually_all.mpr fun i => ?_
    let H := fun t => turn * C.mulVec (s t) i
    have hH : ContinuousAt H 0 := continuousAt_const.mul
      ((continuous_apply i).continuousAt.comp (C.mulVecLin.toContinuousLinearMap.continuous.continuousAt.comp hs))
    have h₀ : H 0 = 0 := by simp [H, hs₀]
    filter_upwards [h, (h₀ ▸ hH.tendsto : Tendsto H (𝓝 0) (𝓝 0)).eventually near_exp_one] with t ht hz
    have ht' : Complex.exp (H t) = 1 := by
      unfold H
      rw [he]
      exact equation_log _ (ht i)
    exact (mul_eq_zero.mp (hz ht')).resolve_left turn_ne
  exact hu.mono fun _ ht => funext ht

private theorem injective_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {h : Vec l → E} {k : E → F} {a : Vec l → F}
    (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k (h 0)) (he : a =ᶠ[𝓝 0] k ∘ h)
    (hi : Function.Injective (fderiv ℂ a 0)) : Function.Injective (fderiv ℂ h 0) := by
  have ht := (hk.differentiableAt.hasFDerivAt.comp 0 hh.differentiableAt.hasFDerivAt).congr_of_eventuallyEq he
  rw [ht.fderiv] at hi
  exact fun x y he => hi (congrArg (fderiv ℂ k (h 0)) he)

private theorem scaled_dim {M : Vec l → Mat (r * r)} (a : ℂ)
    (h : DimAtMost (𝓝 0) (pack ∘ M) q) :
    DimAtMost (𝓝 0) (fun t => pack (a • M t)) q := by
  let L := a • (LinearMap.id : Vec ((r * r) * (r * r)) →ₗ[ℂ] Vec ((r * r) * (r * r)))
  exact h.linearMap L

private theorem injective_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : Vec l → Disk k d} {y : Vec l → E} {j : ℕ} {ψ : Disk k d → Vec j}
    (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0) (hψ : AnalyticAt ℂ ψ (x 0))
    (hin : Function.Injective (fderiv ℂ ψ (x 0)))
    (hg : Function.Injective (fderiv ℂ (fun t => (x t, y t)) 0)) :
    Function.Injective (fderiv ℂ (fun t => (ψ (x t), y t)) 0) := by
  have hu := hx.differentiableAt.hasFDerivAt
  have hv := hy.differentiableAt.hasFDerivAt
  rw [(hu.prodMk hv).fderiv] at hg
  change Function.Injective (fderiv ℂ (fun t => ((ψ ∘ x) t, y t)) 0)
  rw [((hψ.differentiableAt.hasFDerivAt.comp 0 hu).prodMk hv).fderiv]
  intro a b h
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  exact hg (Prod.ext (hin hu) hv)

private theorem analytic_log {u : Vec l → Vec k} (hu : AnalyticAt ℂ u 0) (hn : ∀ i, u 0 i ≠ 0) :
    AnalyticAt ℂ (logValue ∘ u) 0 :=
  analyticAt_pi_iff.mpr fun i => ((analyticAt_pi_iff.mp hu i).inv (hn i)).div_const

/-- The original parameters can be recovered analytically from the base,
the unscaled matrix and the offsets. -/
private theorem immersive (hg : AnalyticAt ℂ g 0) (hi : Function.Injective (fderiv ℂ g 0))
    {b : Disk k d → Vec k} (hb : AnalyticAt ℂ b (g 0).1)
    (hu : ∀ i, (g 0).2.2.1 i ≠ 0) (ha : (g 0).2.2.2 ≠ 0)
    (ha' : ∀ᶠ t in 𝓝 0, (g t).2.2.2 = (g 0).2.2.2)
    {j : ℕ} {ψ : Disk k d → Vec j} (hψ : AnalyticAt ℂ ψ (g 0).1)
    (hψ' : Function.Injective (fderiv ℂ ψ (g 0).1)) :
    Function.Injective (fderiv ℂ (fun t =>
      (ψ (g t).1, (g 0).2.2.2⁻¹ • (g t).2.1, b (g t).1 - logValue (g t).2.2.1)) 0) := by
  let a := (g 0).2.2.2
  let x := fun t => (g t).1
  let y := fun t => (a⁻¹ • (g t).2.1, b (x t) - logValue (g t).2.2.1)
  let K := fun t => (x t, y t)
  let E := Disk k d × Mat (r * r) × Vec k
  let B : E → Vec k := fun v => turn • (b v.1 - v.2.2)
  let F : E → Sample k d r := fun v => (v.1, a • v.2.1, fun i => (B v i)⁻¹, a)
  have hx : AnalyticAt ℂ x 0 := analyticAt_fst.comp hg
  have hM := analyticAt_fst.comp (analyticAt_snd.comp hg)
  have hU : AnalyticAt ℂ (fun t => (g t).2.2.1) 0 :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hg))
  have hy : AnalyticAt ℂ y 0 :=
    ((show AnalyticAt ℂ (fun _ : Vec l => a⁻¹) 0 from analyticAt_const).smul hM).prod
      ((hb.comp_of_eq hx rfl).sub (analytic_log hU hu))
  have hB : AnalyticAt ℂ B (K 0) :=
    (show AnalyticAt ℂ (fun _ : E => turn) (K 0) from analyticAt_const).smul
      ((hb.comp_of_eq (show AnalyticAt ℂ (Prod.fst : E → Disk k d) (K 0) from analyticAt_fst) rfl).sub
        (analyticAt_snd.comp analyticAt_snd))
  have hB' t i : B (K t) i = ((g t).2.2.1 i)⁻¹ := by
    dsimp only [B, K, y]
    rw [sub_sub_cancel, Pi.smul_apply, smul_eq_mul, logValue, mul_div_cancel₀ _ turn_ne]
  have hI : AnalyticAt ℂ (fun v : E => fun i => (B v i)⁻¹) (K 0) := by
    refine analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp hB i).inv ?_
    change B (K 0) i ≠ 0
    rw [hB']
    exact inv_ne_zero (hu i)
  have hF : AnalyticAt ℂ F (K 0) :=
    analyticAt_fst.prod (((show AnalyticAt ℂ (fun _ : E => a) (K 0) from analyticAt_const).smul
      (analyticAt_fst.comp analyticAt_snd)).prod (hI.prod analyticAt_const))
  have he : g =ᶠ[𝓝 0] F ∘ K := by
    filter_upwards [ha'] with t ht
    have hv : (fun i => (B (K t) i)⁻¹) = (g t).2.2.1 := funext fun i => by rw [hB', inv_inv]
    change g t = (x t, a • (a⁻¹ • (g t).2.1), fun i => (B (K t) i)⁻¹, a)
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul, hv, show a = (g t).2.2.2 from ht.symm]
  exact injective_first hx hy hψ hψ' (injective_comp (hx.prod hy) hF he hi)

private theorem analytic_end {N : Fin k → Mat r} (h : Logs N) {s : Vec l → Vec k}
    (hs : AnalyticAt ℂ s 0) : AnalyticAt ℂ (fun t => EndHodge.action (JointCusp.action N (s t))) 0 := by
  have ha := (JointCusp.analytic_action h.commute h.nilp (s 0)).comp hs
  exact (EndHodge.analytic_action_at (JointCusp.action_det h.commute (s 0))).comp_of_eq ha rfl

open MultiGraph (Controlled) in
/-- Each independent exponential relation removes one free logarithmic
parameter from the dimension cost. -/
theorem stationary {P : V.PowerCusp f} {Y : Subvariety A.X} {j : Fin A.n}
    {ψ : Disk k d → Vec A.n} {R : ℝ}
    (hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → A.M.AnalyticSource f x)
    (hg : AnalyticAt ℂ g 0) (hmem : g 0 ∈ domain P Y j ψ R)
    (hψ : AnalyticAt ℂ ψ (g 0).1)
    (hfr : ∀ᶠ t in 𝓝 0, Frames P (g t).1)
    (hY : ∀ᶠ t in 𝓝 0, place P (g t).1 ∈ (Y : Set A.X))
    (hp : ∀ᶠ t in 𝓝 0, Preserves (g t).2.1 V.label
      (JointCusp.action P.N (logValue (g t).2.2.1) * P.F (g t).1))
    (hi : Function.Injective (fderiv ℂ g 0))
    (ha : ∀ᶠ t in 𝓝 0, param (g t) = param (g 0))
    (hdep : DimAtMost (𝓝 0) (fun t => pack (g t).2.1) q)
    (c : Fin p → Fin k → ℤ) (hind : LinearIndependent ℚ (fun i j => (c i j : ℚ)))
    (heq : ∀ᶠ t in 𝓝 0, ∀ i, MultiLog.Equation (c i) (g t).1.1 (g t).2.2.1)
    (hr : q + k ≤ l + p) :
    ∀ᶠ t in 𝓝 0, ψ (g t).1 = ψ (g 0).1 := by
  obtain ⟨hu, hn, ho, hc, hψ', hz₀, S, hS⟩ := hmem
  let x t := (g t).1
  let u t := (g t).2.2.1
  let a := (g 0).2.2.2
  let M t := a⁻¹ • (g t).2.1
  let b := fun (w : Disk k d) (i : Fin k) => branch (u 0 i) ((x 0).1 i) (w.1 i)
  let z t := lifted (b (x t)) (x t)
  let s t := b (x t) - logValue (u t)
  have hx : AnalyticAt ℂ x 0 := analyticAt_fst.comp hg
  have hU : AnalyticAt ℂ u 0 := analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hg))
  have hM : AnalyticAt ℂ M 0 :=
    (show AnalyticAt ℂ (fun _ : Vec l => a⁻¹) 0 from analyticAt_const).smul (analyticAt_fst.comp (analyticAt_snd.comp hg))
  have ht (i) : (x 0).1 i ≠ 0 := (hu i).2.1 ▸ Complex.exp_ne_zero _
  have hb : AnalyticAt ℂ b (x 0) := analyticAt_pi_iff.mpr fun i =>
    (analytic_branch (u 0 i) (ht i)).comp_of_eq (analyticAt_pi_iff.mp analyticAt_fst i) rfl
  have hs : AnalyticAt ℂ s 0 := (hb.comp hx).sub (analytic_log hU fun i => (hu i).1)
  have hb₀ : b (x 0) = logValue (u 0) := funext fun i => branch_at _ (ht i)
  have hs₀ : s 0 = 0 := sub_eq_zero.mpr hb₀
  have hz : AnalyticAt ℂ z 0 := (hb.comp hx).prod (analyticAt_snd.comp hx)
  have hdown : ∀ᶠ t in 𝓝 0, down (b (x t)) = (x t).1 := by
    simp only [funext_iff]
    refine eventually_all.mpr fun i => ?_
    exact ((analyticAt_pi_iff.mp (analyticAt_fst.comp hx) i).continuousAt.eventually_ne (ht i)).mono
      fun t ht => exp_branch (hu i).2.1 ht
  obtain ⟨U, hU', hsU⟩ := offset_space (a := b ∘ x) (u := u) hs.continuousAt hs₀ (fun _ => rfl) c hind
    ((heq.and hdown).mono fun t h => by rw [Function.comp_apply, h.2]; exact h.1)
  have hv : ∀ᶠ t in 𝓝 0, P.value (z t) = place P (x t) := hdown.mono fun t h => value_lifted P h
  have hz' : z 0 = lifted (logValue (u 0)) (x 0) := congrArg (fun v => lifted v (x 0)) hb₀
  have hz₁ : ∃ (ha : z 0 ∈ region k d) (T : P.FullProjector ha), M 0 = T.val := by
    rw [hz']
    exact ⟨hz₀, S, by unfold M; rw [hS, smul_smul, inv_mul_cancel₀ hn, one_smul]⟩
  obtain ⟨h₀, T, hT⟩ := hz₁
  have hplot := P.value_plot hf hz h₀
  have hy : ∀ᶠ t in 𝓝 0, P.value (z t) ∈ (Y : Set A.X) := (hv.and hY).mono fun _ h => h.1.symm ▸ h.2
  change ZilberPink.point (place P (x 0)) ∈ _ at ho
  rw [← hv.self_of_nhds] at ho
  have hchart : ∀ᶠ t in 𝓝 0, A.M.rep (P.value (z t)) j ≠ 0 ∧ A.M.chart j (P.value (z t)) = ψ (x t) := by
    filter_upwards [hv, hx.continuousAt.eventually hc] with t ht h
    rwa [ht]
  have hj := hchart.self_of_nhds.1
  have hconst : ∀ᶠ t in 𝓝 0, (g t).2.2.2 = a := ha.mono fun _ h => congrFun h 0
  have hd : Function.Injective (fderiv ℂ (fun t => (A.M.chart j (P.value (z t)), M t, s t)) 0) := by
    have hh : (fun t => (A.M.chart j (P.value (z t)), M t, s t)) =ᶠ[𝓝 0] (fun t => (ψ (x t), M t, s t)) :=
      hchart.mono fun t h => congrArg (fun a => (a, M t, s t)) h.2
    rw [hh.fderiv_eq]
    exact immersive hg hi hb (fun i => (hu i).1) hn hconst hψ hψ'
  have hdim : DimAtMost (𝓝 0) (pack ∘ M) q := scaled_dim _ hdep
  let G := fun t => EndHodge.action (JointCusp.action P.N (s t))
  let H := fun t => EndHodge.action (JointCusp.action P.N (-s t))
  have hG : Controlled s G := (Controlled.cusp_action P.logs).action
    (.of_forall fun t => JointCusp.action_det P.logs.commute (s t))
  have hH : Controlled s H := (Controlled.cusp_action_neg P.logs).action
    (.of_forall fun t => JointCusp.action_det P.logs.commute (-s t))
  have hzero : G 0 * M 0 * H 0 = T.val := by simp [G, H, hs₀, hT]
  have hpr : ∀ᶠ t in 𝓝 0, Preserves (G t * M t * H t) V.label (P.H (z t)) := by
    filter_upwards [hfr, hp, hdown] with t hfr hp hdown
    apply (hfr.iff hdown _).mp
    have hh : Preserves (M t) V.label (JointCusp.action P.N (logValue (u t)) * P.F (x t)) :=
      (preserves_smul_iff (inv_ne_zero hn)).mpr hp
    simpa only [G, H, s, neg_sub] using hh.joint (z := b (x t)) P.logs.commute
  have hsbase := P.optimal_offsets hz h₀ hplot hM hs (analytic_end P.logs hs).continuousAt
    (analytic_end P.logs hs.neg).continuousAt hG hH hy ho T hzero hpr hdim (DimAtMost.of_submodule U hsU)
    hj hd (by omega)
  filter_upwards [hchart, hsbase] with t ht h
  exact ht.2.symm.trans ((congrArg (A.M.chart j) h).trans hchart.self_of_nhds.2)

end
end ZilberPink.Coordinates.ManyDisk
