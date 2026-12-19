import ZilberPink.YDDistribution
import ZilberPink.YDArclength
import ZilberPink.YDAdjacent

/-!
# Disk chains for positive energy on an open planar domain

Use the ordinary Euclidean gradient and the positive
Laplacian from the weak chain rule.
-/

namespace ZilberPink.Energy

open Set Filter MeasureTheory Function

noncomputable section

variable {U B : Set ℂ} {e : ℂ → ℝ} {μ : Measure ℂ}

namespace Weak

theorem disk_flux (hU : IsOpen U) (he : LocallyLipschitzOn U e) (hm : Measurable e)
    (hp : ∀ x ∈ U, 0 < e x) (h : Laplacian U (reciprocal ∘ e) μ)
    (hB : IsCompact B) (hu : B ⊆ U) :
    IntegrableOn (fun x => ‖fderiv ℝ (Real.log ∘ e) x‖^2) B ∧
      IntegrableOn (density e) B ∧ (∫ x in B, density e x) ≤ (potentialMeasure e μ).real B := by
  have hl := local_comp (f := Real.log) he fun x hx => Real.contDiffAt_log.mpr (hp x hx).ne'
  obtain ⟨K,hK⟩ := (bounds_on_compact hU hl hB hu).1
  have hme := hB.isClosed.measurableSet
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_ne_top
  have hi : IntegrableOn (fun x => ‖fderiv ℝ (Real.log ∘ e) x‖^2) B := by
    refine Integrable.of_bound ((measurable_fderiv ℝ (Real.log ∘ e)).norm.pow_const 2).aestronglyMeasurable
      ((K:ℝ)^2) ?_
    filter_upwards [ae_restrict_mem hme] with x hx
    rw [norm_pow,norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK x hx) _
  have hc : ContinuousOn (flux ∘ e) U := by
    have hy := he.continuousOn
    apply (continuousOn_const.mul hy).div ((continuousOn_const.add hy).pow 3)
    intro x hx
    have := hp x hx
    change (1+e x)^3 ≠ 0
    positivity
  have hd : IntegrableOn (density e) B := integrable_factor hB hu hi hc
  have hn : ∀ᵐ x ∂volume.restrict B, 0 ≤ density e x := by
    filter_upwards [ae_restrict_mem hme] with x hx
    have := hp x (hu hx)
    unfold density flux
    positivity
  refine ⟨hi,hd,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hd.aestronglyMeasurable,← withDensity_apply _ hme]
  exact ENNReal.toReal_mono ((potential_laplacian hU hm he hp h).finite B hB hu) (density_le e μ B)

end Weak

namespace PathDisks

variable {s t u v E : ℝ} (P : PathDisks s t) {q : ℂ → ℝ}

theorem planar_chain (hU : IsOpen U) (he : LocallyLipschitzOn U e) (hm : Measurable e)
    (hp : ∀ x ∈ U, 0 < e x) (h : Weak.Laplacian U (Weak.reciprocal ∘ e) μ)
    (hq : ContinuousOn q U) (hsub : tsupport q ⊆ U) (hqc : HasCompactSupport q) (hqn : ∀ x ∈ U, 0 ≤ q x)
    (hs : s ≤ u) (hu : u ≤ v) (ht : v ≤ t) (hD : ∀ a ∈ Icc u v, (P.D a).region ⊆ U)
    (hreg : ∀ a ∈ Icc u v, ∃ K : NNReal, LipschitzOnWith K (Real.log ∘ e) (P.D a).region ∧
      (K:ℝ) * (P.D a).radius ≤ Real.log 2 / 8)
    (hone : ∀ a ∈ Icc u v, ∀ x ∈ (P.D a).region, e x ≤ 4*E → q x = 1)
    (h₀ : e (P.D u).center = E) (h₁ : e (P.D v).center = 2*E)
    (hb : ∀ a ∈ Icc u v, e (P.D a).center ∈ Icc E (2*E)) :
    ∃ C : MeasuredChain ℂ E 16 8, (C.last : ℝ)+1 ≤ 3*P.cost t+2 ∧
      C.test = q ∧ C.e = e ∧ C.lap = Weak.potentialMeasure e μ := by
  have hE : 0 < E := h₀ ▸ hp _ (hD _ (left_mem_Icc.mpr hu) (Metric.mem_closedBall_self (P.D u).pos.le))
  have hf := (Weak.potential_laplacian hU hm he hp h).finite (tsupport q) hqc hsub
  have hi : Integrable q (Weak.potentialMeasure e μ) :=
    (integrableOn_iff_integrable_of_support_subset subset_closure).mp (Weak.integrable_local hqc hsub hf hq)
  have hn (x : ℂ) : 0 ≤ q x := by
    by_cases hx : x ∈ tsupport q
    · exact hqn x (hsub hx)
    rw [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨n,w,hn',hw₀,hw₁,hw,hadj⟩ := P.exists_mesh hs hu ht
  let D := fun i => P.D (w i)
  choose K hK hK' using fun i => hreg (w i) (hw i)
  have hflux (i : ℕ) := Weak.disk_flux hU he hm hp h (D i).compact (hD _ (hw i))
  have he' (i : ℕ) (x : ℂ) (hx : x ∈ (D i).region) : 0 < e x := hp _ (hD _ (hw i) hx)
  have ho (i : ℕ) (x : ℂ) (hx : x ∈ (D i).region) :
      |Real.log (e x) - Real.log (e (D i).center)| ≤ Real.log 2 / 8 := by
    have hh := (hK i).dist_le_mul x hx (D i).center (Metric.mem_closedBall_self (D i).pos.le)
    rw [Real.dist_eq] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hx (K i).coe_nonneg).trans (hK' i))
  let C : MeasuredChain ℂ E 16 8 := {
    last := n
    mu := volume
    lap := Weak.potentialMeasure e μ
    test := q
    e := e
    gradSq := fun x => ‖fderiv ℝ (Real.log ∘ e) x‖^2
    disk := fun i => (D i).region
    centerEnergy := fun i => e (D i).center
    nu := fun i => (D i).prob
    lens := fun i => ((D i).lens (D (i+1))).prob
    test_int := hi
    test_nn := hn
    test_one := fun i _ x hx => hone _ (hw i) x hx
      (in_band hE (he' i x hx) (hb _ (hw i)).1 (hb _ (hw i)).2 (ho i x hx)).2
    measurable := fun i _ => (D i).measurable
    pos := fun i _ => he' i
    start := by unfold D; rw [hw₀,h₀]
    finish := by unfold D; rw [hw₁,h₁]
    centers := fun i _ => hb _ (hw i)
    osc := fun i _ => ho i
    grad_nn := fun _ => sq_nonneg _
    grad_int := fun i _ => (hflux i).1
    flux_int := fun i _ => (hflux i).2.1
    flux_bound := fun i _ => (hflux i).2.2
    prob := fun _ _ => inferInstance
    probLens := fun _ _ => inferInstance
    carried := fun i _ => (D i).carried
    avg_int := fun i _ => (D i).integrable (hK i).continuousOn
    overlap := fun i hi' => (hadj i hi').2.1.lens_le
    poincare := fun i _ => (D i).poincare_lipschitzOn (hK i) }
  exact ⟨C,hn',rfl,rfl,rfl⟩

end PathDisks
end
end ZilberPink.Energy
