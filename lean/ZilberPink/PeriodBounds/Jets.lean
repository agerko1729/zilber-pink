import Mathlib.Analysis.Calculus.FDeriv.Mul
import ZilberPink.AnalyticZeroCharts

/-!
# Directional derivatives of a projective lift

Directions are listed from the innermost derivative outwards.
The scalar connection term allows a change of local generator.
-/

namespace ZilberPink.Coordinates.Wronskian

open Set Filter
open scoped Topology
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {v w : E → F} {x : E} {ω η : E → E → ℂ}

def partialD (a : E) (v : E → F) (x : E) : F := fderiv ℂ v x a

def step (ω : E → E → ℂ) (a : E) (v : E → F) (x : E) : F :=
  partialD a v x + ω a x • v x

def jet (ω : E → E → ℂ) (v : E → F) : List E → E → F
  | [] => v
  | a :: l => jet ω (step ω a v) l

def RegularAt (ω : E → E → ℂ) (x : E) : Prop := ∀ a, AnalyticAt ℂ (ω a) x

theorem regular_zero (x : E) : RegularAt 0 x := fun _ => analyticAt_const

theorem analytic_partial (hv : AnalyticAt ℂ v x) (a : E) : AnalyticAt ℂ (partialD a v) x :=
  ((ContinuousLinearMap.apply ℂ F a).analyticAt _).comp hv.fderiv

theorem analytic_step (hv : AnalyticAt ℂ v x) (hω : RegularAt ω x) (a : E) :
    AnalyticAt ℂ (step ω a v) x :=
  (analytic_partial hv a).add ((hω a).smul hv)

theorem analytic_jet (hv : AnalyticAt ℂ v x) (hω : RegularAt ω x) (l : List E) :
    AnalyticAt ℂ (jet ω v l) x := by
  induction l generalizing v with
  | nil => exact hv
  | cons a l ih => exact ih (analytic_step hv hω a)

omit [CompleteSpace F] in
theorem jet_congr (he : v =ᶠ[𝓝 x] w) (hω : ∀ a, ω a =ᶠ[𝓝 x] η a) (l : List E) :
    jet ω v l =ᶠ[𝓝 x] jet η w l := by
  induction l generalizing v w with
  | nil => exact he
  | cons a l ih =>
    apply ih
    filter_upwards [he.eventually_nhds, hω a] with y h h'
    change v =ᶠ[𝓝 y] w at h
    simp only [step, partialD, h.fderiv_eq, h.eq_of_nhds, h']

theorem jet_add (hv : AnalyticAt ℂ v x) (hw : AnalyticAt ℂ w x)
    (hω : RegularAt ω x) (l : List E) :
    jet ω (v + w) l =ᶠ[𝓝 x] jet ω v l + jet ω w l := by
  induction l generalizing v w with
  | nil => exact EventuallyEq.rfl
  | cons a l ih =>
    have he : step ω a (v + w) =ᶠ[𝓝 x] step ω a v + step ω a w := by
      filter_upwards [hv.eventually_analyticAt, hw.eventually_analyticAt] with y h k
      simp only [step, partialD, Pi.add_apply, fderiv_add h.differentiableAt k.differentiableAt,
        ContinuousLinearMap.add_apply, smul_add]
      abel
    exact (jet_congr he (fun _ => .rfl) l).trans
      (ih (analytic_step hv hω a) (analytic_step hw hω a))

theorem jet_map (L : F →L[ℂ] G) (hv : AnalyticAt ℂ v x) (hω : RegularAt ω x) (l : List E) :
    jet ω (L ∘ v) l =ᶠ[𝓝 x] L ∘ jet ω v l := by
  induction l generalizing v with
  | nil => exact EventuallyEq.rfl
  | cons a l ih =>
    have he : step ω a (L ∘ v) =ᶠ[𝓝 x] L ∘ step ω a v := by
      filter_upwards [hv.eventually_analyticAt] with y h
      simp only [step, partialD, (L.hasFDerivAt.comp y h.differentiableAt.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, Function.comp_apply, map_add, map_smul]
    exact (jet_congr he (fun _ => .rfl) l).trans (ih (analytic_step hv hω a))

omit [CompleteSpace F] in
theorem jet_raw (a : E) (l : List E) (v : E → F) :
    jet 0 v (a :: l) = jet 0 (partialD a v) l := by
  have : step 0 a v = partialD a v := by funext t; simp [step]
  simp only [jet, this]

omit [CompleteSpace F] in
theorem jet_snoc (a : E) (l : List E) (v : E → F) (ω : E → E → ℂ) :
    jet ω v (l ++ [a]) = step ω a (jet ω v l) := by
  induction l generalizing v with
  | nil => rfl
  | cons b l ih => exact ih _

omit [CompleteSpace F] in
theorem step_mul {c : E → ℂ} (hc : AnalyticAt ℂ c x) (hv : AnalyticAt ℂ v x) (a : E) :
    step ω a (fun t => c t • v t) x =
      c x • partialD a v x + step ω a c x • v x := by
  unfold step partialD
  rw [(hc.differentiableAt.hasFDerivAt.fun_smul hv.differentiableAt.hasFDerivAt).fderiv]
  simp [add_smul, smul_smul, add_assoc]

/-- If all shorter raw derivatives vanish, only the leading product term survives. -/
theorem leading {c : E → ℂ} (hc : AnalyticAt ℂ c x) (hv : AnalyticAt ℂ v x)
    (hω : RegularAt ω x) (l : List E)
    (hz : ∀ k : List E, k.length < l.length → jet 0 v k x = 0) :
    jet ω (fun t => c t • v t) l x = c x • jet 0 v l x := by
  induction l generalizing c v with
  | nil => rfl
  | cons a l ih =>
    let p := fun t => c t • partialD a v t
    let q := fun t => step ω a c t • v t
    have hp : AnalyticAt ℂ p x := hc.smul (analytic_partial hv a)
    have hq : AnalyticAt ℂ q x := (analytic_step hc hω a).smul hv
    have he : step ω a (fun t => c t • v t) =ᶠ[𝓝 x] p + q := by
      filter_upwards [hc.eventually_analyticAt, hv.eventually_analyticAt] with t h₁ h₂
      exact step_mul h₁ h₂ a
    have h₁ : jet ω p l x = c x • jet 0 v (a :: l) x := by
      rw [jet_raw]
      apply ih hc (analytic_partial hv a)
      intro k hk
      rw [← jet_raw]
      apply hz
      simpa using hk
    have h₂ : jet ω q l x = 0 := by
      have hh := ih (analytic_step hc hω a) hv (fun k hk => hz k (by simp; omega))
      rw [hz l (by simp), smul_zero] at hh
      exact hh
    change jet ω (step ω a _) l x = _
    rw [(jet_congr he (fun _ => .rfl) l).eq_of_nhds, (jet_add hp hq hω l).eq_of_nhds,
       Pi.add_apply, h₁, h₂, add_zero]

theorem diagonal (hv : AnalyticAt ℂ v x) (a : E) (n : ℕ) :
    jet 0 v (List.replicate n a) x = iteratedFDeriv ℂ n v x (fun _ => a) := by
  induction n generalizing x with
  | zero => simp [jet]
  | succ n ih =>
    let L : (E [×n]→L[ℂ] F) →L[ℂ] F :=
      { toFun := fun A => A (fun _ => a)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_eval_const _ }
    have he : jet 0 v (List.replicate n a) =ᶠ[𝓝 x] L ∘ iteratedFDeriv ℂ n v :=
      hv.eventually_analyticAt.mono fun y hy => ih hy
    have han : AnalyticOnNhd ℂ v {x} := fun _ hy => (mem_singleton_iff.mp hy) ▸ hv
    have hD : DifferentiableAt ℂ (iteratedFDeriv ℂ n v) x :=
      (han.iteratedFDeriv n _ rfl).differentiableAt
    rw [List.replicate_succ', jet_snoc, iteratedFDeriv_succ_apply_left]
    simp only [step, Pi.zero_apply, zero_smul, add_zero, partialD, he.fderiv_eq,
      (L.hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
    rfl

/-- A closed linear subspace contains the germ iff it contains every direction word. -/
theorem near_of_jets (hv : AnalyticAt ℂ v x) (S : Submodule ℂ F) (hc : IsClosed (S : Set F))
    (hj : ∀ l : List E, jet 0 v l x ∈ S) : ∀ᶠ y in 𝓝 x, v y ∈ S := by
  obtain ⟨p, r, hp⟩ := hv
  have ht : Tendsto (fun y : E => y - x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun y : E => y - x)).tendsto x
  filter_upwards [ht.eventually (Metric.eball_mem_nhds (0 : E) hp.r_pos)] with y hy
  have he := (hp.hasSum_iteratedFDeriv hy).tsum_eq
  rw [add_sub_cancel] at he
  rw [← he]
  apply tsum_mem hc
  intro n
  apply S.smul_mem
  rw [← diagonal ⟨p, r, hp⟩]
  exact hj _

def shift (b : E) (p : ℂ) (t : E) : E := b + p • t

theorem analytic_shift (b : E) (p : ℂ) (t : E) : AnalyticAt ℂ (shift b p) t :=
  analyticAt_const.add (analyticAt_const.smul analyticAt_id)

omit [CompleteSpace F] in
theorem partial_shift (b : E) (p : ℂ) (a : E) (hv : DifferentiableAt ℂ v (shift b p x)) :
    partialD a (v ∘ shift b p) x = p • partialD a v (shift b p x) := by
  have h : HasFDerivAt (shift b p) (p • ContinuousLinearMap.id ℂ E) x :=
    ((hasFDerivAt_id x).const_smul p).const_add b
  rw [partialD, (hv.hasFDerivAt.comp x h).fderiv]
  simp [partialD]

theorem jet_const (p : ℂ) (hv : AnalyticAt ℂ v x) (hω : RegularAt ω x) (l : List E) :
    jet ω (fun t => p • v t) l =ᶠ[𝓝 x] fun t => p • jet ω v l t :=
  jet_map (p • ContinuousLinearMap.id ℂ F) hv hω l

/-- Equivariance under translation, dilation, and a scalar change of frame. -/
theorem jet_change (b : E) (p : ℂ) {c : E → ℂ} (hc : AnalyticAt ℂ c x)
    (hv : AnalyticAt ℂ v (shift b p x)) (hω : RegularAt ω x) (hη : RegularAt η (shift b p x))
    (he : ∀ a, step ω a c =ᶠ[𝓝 x] fun t => p * c t * η a (shift b p t)) (l : List E) :
    jet ω (fun t => c t • v (shift b p t)) l =ᶠ[𝓝 x]
      fun t => (p^l.length * c t) • jet η v l (shift b p t) := by
  have h := analytic_shift b p x
  induction l generalizing v with
  | nil => simp [jet]
  | cons a l ih =>
    let w := step η a v
    have hw := analytic_step hv hη a
    let w' := fun t => c t • w (shift b p t)
    have hh : step ω a (fun t => c t • v (shift b p t)) =ᶠ[𝓝 x] fun t => p • w' t := by
      filter_upwards [hc.eventually_analyticAt, h.continuousAt.eventually hv.eventually_analyticAt,
        he a] with t hct hvt het
      change step ω a (fun u => c u • (v ∘ shift b p) u) t = _
      rw [step_mul hct (hvt.comp (analytic_shift b p t)), partial_shift b p a hvt.differentiableAt, het]
      simp [w', w, step, smul_add, smul_smul, mul_comm, mul_assoc]
    have hw' : AnalyticAt ℂ w' x := hc.smul (hw.comp h)
    filter_upwards [jet_congr (ω := ω) hh (fun _ => .rfl) l, jet_const p hw' hω l, ih hw]
      with t h₁ h₂ h₃
    change jet ω w' l t = _ at h₃
    rw [jet, h₁, h₂, h₃, jet, List.length_cons, pow_succ', smul_smul, mul_assoc]

theorem jet_shift (b : E) (p : ℂ) (hv : AnalyticAt ℂ v (shift b p x)) (l : List E) :
    jet 0 (v ∘ shift b p) l =ᶠ[𝓝 x] fun t => p^l.length • jet 0 v l (shift b p t) := by
  have he : ∀ a, step 0 a (fun _ : E => (1 : ℂ)) =ᶠ[𝓝 x]
      fun t => p * 1 * (0 : E → E → ℂ) a (shift b p t) := fun _ =>
    Eventually.of_forall fun t => by simp [step, partialD]
  simpa only [one_smul, mul_one, Function.comp_def] using
    jet_change b p analyticAt_const hv (regular_zero _) (regular_zero _) he l

end
end ZilberPink.Coordinates.Wronskian

/-! ## Transverse jets of a jointly holomorphic family -/

namespace ZilberPink.Coordinates.Wronskian

open Filter
open scoped Topology
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {v : ℂ × E → F} {x : ℂ × E}

theorem analytic_transverse_partial (hv : AnalyticAt ℂ v x) (a : E) :
    AnalyticAt ℂ (fun y : ℂ × E => partialD a (fun u => v (y.1, u)) y.2) x := by
  apply (analytic_partial hv (0, a)).congr
  filter_upwards [hv.eventually_analyticAt] with y hy
  have hf := (hasFDerivAt_const (𝕜 := ℂ) y.1 y.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) y.2)
  exact (DFunLike.congr_fun (hy.differentiableAt.hasFDerivAt.comp y.2 hf).fderiv a).symm

theorem analytic_transverse_jet {ω : E → ℂ × E → ℂ}
    (hv : AnalyticAt ℂ v x) (hω : ∀ a, AnalyticAt ℂ (ω a) x) (l : List E) :
    AnalyticAt ℂ (fun y : ℂ × E => jet (fun a u => ω a (y.1, u)) (fun u => v (y.1, u)) l y.2) x := by
  induction l generalizing v with
  | nil => exact hv
  | cons a l ih => exact ih ((analytic_transverse_partial hv a).add ((hω a).smul hv))

end
end ZilberPink.Coordinates.Wronskian
