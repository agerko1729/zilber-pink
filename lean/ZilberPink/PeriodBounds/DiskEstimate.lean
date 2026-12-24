import ZilberPink.PeriodBounds.Wronskian
import ZilberPink.PlaneFlagMeromorphic

/-! # Meromorphic dependence of the transverse Wronskian connection -/

namespace ZilberPink.Coordinates.Wronskian

open Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {d m : ℕ} {v : ℂ × Vec d → Vec m}

private theorem joint_delta (hv : AnalyticAt ℂ v 0) (J : Words (Vec d) m) :
    AnalyticAt ℂ (fun x : ℂ × Vec d => delta (fun u => v (x.1, u)) J x.2) 0 := by
  unfold delta
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => analyticAt_pi_iff.mp
      (analytic_transverse_jet (ω := 0) hv (fun _ => analyticAt_const) (J i)) (σ i))

private theorem on_axis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ × Vec d → F} (h : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun t => f (t, 0)) 0 :=
  h.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

theorem analytic_transverse_delta (hv : AnalyticAt ℂ v 0) (J : Words (Vec d) m) :
    AnalyticAt ℂ (fun t => delta (fun u => v (t, u)) J 0) 0 :=
  on_axis (joint_delta hv J)

private theorem on_slices {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ × Vec d → F} (h : AnalyticAt ℂ f 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (fun u => f (t, u)) 0 := by
  have ht : Tendsto (fun t : ℂ => (t, (0 : Vec d))) (𝓝[≠] 0) (𝓝 0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h.eventually_analyticAt] with t ht
  exact ht.comp (analyticAt_const.prod analyticAt_id)

/-- The transverse neighborhood may shrink as the parameter tends to zero.
The numerator and denominator extend jointly through the origin. -/
private def Fraction (f : ℂ → Vec d → Vec m) : Prop :=
  ∃ (B : ℂ × Vec d → ℂ) (A : ℂ × Vec d → Vec m), AnalyticAt ℂ B 0 ∧ AnalyticAt ℂ A 0 ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), B (t, 0) ≠ 0 ∧ ∀ᶠ u in 𝓝 0, B (t, u) • f t u = A (t, u)

variable {f : ℂ → Vec d → Vec m}

private theorem Fraction.analytic (h : Fraction f) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (f t) 0 := by
  obtain ⟨B, A, hB, hA, he⟩ := h
  filter_upwards [on_slices hB, on_slices hA, he] with t hb ha he
  apply ((hb.inv he.1).smul ha).congr
  filter_upwards [he.2, hb.continuousAt.eventually_ne he.1] with u hu hn
  change (B (t, u))⁻¹ • A (t, u) = _
  rw [← hu, smul_smul, inv_mul_cancel₀ hn, one_smul]

private theorem Fraction.mero (h : Fraction f) (i : Fin m) :
    MeromorphicAt (fun t => f t 0 i) 0 := by
  obtain ⟨B, A, hB, hA, he⟩ := h
  apply ((on_axis hB).meromorphicAt.inv.mul
    (analyticAt_pi_iff.mp (on_axis hA) i).meromorphicAt).congr
  filter_upwards [he] with t ht
  change (B (t, 0))⁻¹ * A (t, 0) i = _
  rw [← ht.2.self_of_nhds, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht.1, one_mul]

private theorem Fraction.next (h : Fraction f) {C D : ℂ × Vec d → ℂ}
    (hc : AnalyticAt ℂ C 0) (hd : AnalyticAt ℂ D 0) (hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), D (t, 0) ≠ 0)
    (a : Vec d) {ω : ℂ → Vec d → Vec d → ℂ} (hw : ∀ t u, ω t a u = C (t, u) / D (t, u)) :
    Fraction (fun t => step (ω t) a (f t)) := by
  have hf := h.analytic
  obtain ⟨B, A, hB, hA, he⟩ := h
  refine ⟨_, _, (hd.mul hB).mul hB, ((hd.mul hB).smul (analytic_transverse_partial hA a)).add
    (((hc.mul hB).sub (hd.mul (analytic_transverse_partial hB a))).smul hA), ?_⟩
  filter_upwards [he, hn, hf, on_slices hd, on_slices hB] with t he hn hf hd hb
  refine ⟨mul_ne_zero (mul_ne_zero hn he.1) he.1, ?_⟩
  have he' : (fun u => B (t, u) • f t u) =ᶠ[𝓝 0] fun u => A (t, u) := he.2
  filter_upwards [he'.eventuallyEq_nhds, hd.continuousAt.eventually_ne hn,
    hb.eventually_analyticAt, hf.eventually_analyticAt] with u hu hd hb hf
  have hp : partialD a (fun u => A (t, u)) u =
      B (t, u) • partialD a (f t) u + partialD a (fun u => B (t, u)) u • f t u := by
    have hh := step_mul (ω := 0) hb hf a
    simp only [step, Pi.zero_apply, zero_smul, add_zero] at hh
    unfold partialD
    rw [← hu.fderiv_eq]
    exact hh
  have ha : B (t, u) • f t u = A (t, u) := hu.eq_of_nhds
  have hw' : C (t, u) = D (t, u) * ω t a u := by rw [hw, mul_div_cancel₀ _ hd]
  change (D (t, u) * B (t, u) * B (t, u)) • (partialD a (f t) u + ω t a u • f t u) =
    (D (t, u) * B (t, u)) • partialD a (fun u => A (t, u)) u +
    (C (t, u) * B (t, u) - D (t, u) * partialD a (fun u => B (t, u)) u) • A (t, u)
  rw [hp, ← ha, hw']
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The matrix expression is meromorphic even with Lean's totalized inverse.
To use it as a connection in a basis one must also check that the corrected frame
is nonsingular, for instance by minimality of the Wronskian. -/
theorem meromorphic_transverse_connection (hv : AnalyticAt ℂ v 0) (J : Words (Vec d) m)
    (hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), delta (fun u => v (t, u)) J 0 ≠ 0)
    (a : Vec d) (i j : Fin m) :
    MeromorphicAt (fun t => connection (fun u => v (t, u)) J a 0 i j) 0 := by
  let ω t := potential (fun u => v (t, u)) J
  let X t := basisFrame (fun u => v (t, u)) J
  have hd := joint_delta hv J
  have h (l : List (Vec d)) : Fraction (fun t => jet (ω t) (fun u => v (t, u)) l) := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨fun _ => 1, v, analyticAt_const, hv, by simp [jet]⟩
    | append_singleton l b ih =>
      simp_rw [jet_snoc]
      refine ih.next ((analytic_transverse_partial hd b).neg.mul
        (analyticAt_const (v := (m : ℂ)⁻¹))) hd hn b ?_
      intro t u
      simp only [ω, potential, div_eq_mul_inv, mul_inv, Pi.mul_apply, Pi.neg_apply, mul_assoc]
  have hi := PlaneBundle.mero_inv (F := fun t => X t 0) (fun i j => (h (J j)).mero i)
  refine PlaneFlag.mero_mul hi ?_ i j
  intro s l
  apply ((h (J l ++ [a])).mero s).congr
  filter_upwards [eventually_all.mpr (fun j => (h (J j)).analytic)] with t ht
  have hx : AnalyticAt ℂ (X t) 0 := analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp (ht j) i
  let L : Mat m →L[ℂ] Vec m := LinearMap.toContinuousLinearMap
    { toFun := fun M => M.col l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he := DFunLike.congr_fun (L.hasFDerivAt.comp 0 hx.differentiableAt.hasFDerivAt).fderiv a
  rw [jet_snoc]
  exact congrArg (fun u : Vec m => u s + ω t a 0 * X t 0 s l) he

end
end ZilberPink.Coordinates.Wronskian

/-!
## A fixed projection on a punctured disk

After untwisting, the span of the flag may move as the disk parameter
varies. One projection that works at a single good parameter in the
analyticity disk works on a smaller punctured disk by the identity
theorem. No regularity of the changes of marking in that parameter
is assumed.
-/

namespace ZilberPink.Coordinates.Wronskian

open Set Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {d m s : ℕ} {v : ℂ → Vec d → Vec m} {F : ℂ × Vec d → Vec s}
  {p : ℂ → ℂ} {J : Words (Vec d) m}

def Matches (v : ℂ → Vec d → Vec m) (F : ℂ × Vec d → Vec s) (p : ℂ → ℂ) (t : ℂ) : Prop :=
  ∃ (L : Vec m →ₗ[ℂ] Vec s) (c : Vec d → ℂ), Function.Injective L ∧ AnalyticAt ℂ c 0 ∧ c 0 ≠ 0 ∧
    (fun u => F (t, u)) =ᶠ[𝓝 0] fun u => c u • L (v t (p t • u))

private def slice (F : ℂ × Vec d → Vec s) (P : Vec s →ₗ[ℂ] Vec m) (t : ℂ) (u : Vec d) :=
  P (F (t, u))

private theorem project_eq {t : ℂ} {L : Vec m →ₗ[ℂ] Vec s} {c : Vec d → ℂ}
    (he : (fun u => F (t, u)) =ᶠ[𝓝 0] fun u => c u • L (v t (p t • u)))
    (P : Vec s →ₗ[ℂ] Vec m) :
    slice F P t =ᶠ[𝓝 0] fun u => c u • act (LinearMap.toMatrix' (P.comp L)) (v t (shift 0 (p t) u)) := by
  filter_upwards [he] with u hu
  change P (F (t, u)) = c u • (LinearMap.toMatrix' (P.comp L)).mulVec (v t (0 + p t • u))
  rw [hu, map_smul, zero_add, LinearMap.toMatrix'_mulVec]
  rfl

private theorem analytic_slice {t : ℂ} (hF : AnalyticAt ℂ F (t, 0))
    (P : Vec s →ₗ[ℂ] Vec m) (J : Words (Vec d) m) :
    AnalyticAt ℂ (fun z => delta (slice F P z) J 0) t := by
  let g := P.toContinuousLinearMap ∘ F
  have hg : AnalyticAt ℂ g (t, 0) := (P.toContinuousLinearMap.analyticAt _).comp hF
  have h : AnalyticAt ℂ (fun x : ℂ × Vec d => frame 0 (slice F P x.1) J x.2) (t, 0) :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp
      (analytic_transverse_jet (ω := 0) hg (fun _ => analyticAt_const) (J j)) i
  exact (det_analytic h).comp_of_eq (show AnalyticAt ℂ (fun z : ℂ => (z, (0:Vec d))) t
    from analyticAt_id.prod analyticAt_const) rfl

private theorem exists_projection (hF : AnalyticAt ℂ F 0) (hv : ∀ t, AnalyticAt ℂ (v t) 0)
    (hj : ∀ t, Minimal (v t) J 0) (hp : ∀ᶠ t in 𝓝[≠] (0:ℂ), p t ≠ 0)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), Matches v F p t) (hn : ∃ᶠ t in 𝓝[≠] (0:ℂ), delta (v t) J 0 ≠ 0) :
    ∃ P : Vec s →ₗ[ℂ] Vec m, ∀ᶠ t in 𝓝[≠] (0:ℂ), delta (slice F P t) J 0 ≠ 0 := by
  have ha : ∀ᶠ t in 𝓝 (0:ℂ), AnalyticAt ℂ F (t, 0) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hF.eventually_analyticAt
  obtain ⟨r, hr, hrad⟩ := Metric.mem_nhds_iff.mp ha
  have hb : ∀ᶠ t in 𝓝[≠] (0:ℂ), t ∈ Metric.ball 0 r :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)
  obtain ⟨t, ht, hpt, hbt, L, c, hL, hc, hc', he⟩ := (hn.and_eventually (hp.and (hb.and h))).exists
  let P := L.leftInverse
  have hP : P.comp L = LinearMap.id := LinearMap.ext fun u =>
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hL) u
  have hv' : AnalyticAt ℂ (v t) (shift 0 (p t) 0) := by simpa [shift] using hv t
  have hj' : Minimal (v t) J (shift 0 (p t) 0) := by simpa [shift] using hj t
  have hu : delta (slice F P t) J 0 ≠ 0 := by
    rw [delta_change hv' hc (project_eq he P) hj', hP, LinearMap.toMatrix'_id, det_one,
      one_mul, shift, smul_zero, add_zero]
    exact mul_ne_zero (pow_ne_zero _ hc') (mul_ne_zero ht (dilation_ne J hpt))
  have hball : AnalyticOnNhd ℂ (fun z => delta (slice F P z) J 0) (Metric.ball 0 r) :=
    fun _ hz => analytic_slice (hrad hz) P J
  have hz := Metric.mem_ball_self (x := (0:ℂ)) hr
  refine ⟨P, (hball _ hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_⟩
  intro he
  exact hu (hball.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hz he hbt)

theorem disk_estimate (hm : 0 < m) (hF : AnalyticAt ℂ F 0) (hv : ∀ t, AnalyticAt ℂ (v t) 0)
    (hj : ∀ t, ∀ᶠ u in 𝓝 0, Minimal (v t) J u) (hp : AnalyticAt ℂ p 0)
    (hp' : ∀ᶠ t in 𝓝[≠] (0:ℂ), p t ≠ 0) (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), Matches v F p t)
    (hn : ∃ᶠ t in 𝓝[≠] (0:ℂ), delta (v t) J 0 ≠ 0) :
    (∀ᶠ t in 𝓝[≠] (0:ℂ), delta (v t) J 0 ≠ 0) ∧
      ∀ a i j, MeromorphicAt (fun t => connection (v t) J a 0 i j) 0 := by
  obtain ⟨P, hP⟩ := exists_projection hF hv (fun t => (hj t).self_of_nhds) hp' h hn
  have hv' (t) : AnalyticAt ℂ (v t) (shift 0 (p t) 0) := by simpa [shift] using hv t
  have hj' (t) : ∀ᶠ u in 𝓝 (shift 0 (p t) 0), Minimal (v t) J u := by simpa [shift] using hj t
  constructor
  · filter_upwards [h, hP] with t hh hh' hz
    obtain ⟨L, c, _, hc, _, he⟩ := hh
    apply hh'
    rw [delta_change (hv' t) hc (project_eq he P) (hj' t).self_of_nhds, shift, smul_zero, add_zero,
      hz, mul_zero, zero_mul, mul_zero]
  intro a i j
  have hg := (P.toContinuousLinearMap.analyticAt _).comp hF
  have hC := meromorphic_transverse_connection hg J hP a i j
  have h₁ := (hp.pow (J i).length).meromorphicAt
  have h₂ := (hp.mul (hp.pow (J j).length)).meromorphicAt
  apply ((h₁.mul hC).div h₂).congr
  filter_upwards [h, hP, hp'] with t hh hh' hpt
  obtain ⟨L, c, _, hc, _, he⟩ := hh
  have ht := connection_change hm (hv' t) hc (project_eq he P) (hj' t) hh' a
  have hij := congrArg (fun A : Mat m => A i j) ht
  simp only [shift, smul_zero, add_zero, dilation, diagonal_mul, Matrix.smul_apply, mul_diagonal,
    smul_eq_mul] at hij
  change p t ^ _ * connection (slice F P t) J a 0 i j / (p t * p t ^ _) = _
  rw [hij, div_eq_iff (mul_ne_zero hpt (pow_ne_zero _ hpt))]
  ring

end
end ZilberPink.Coordinates.Wronskian
