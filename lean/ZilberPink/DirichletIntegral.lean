import ZilberPink.DirichletDirections
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of smooth families on a compact truncation
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set MeasureTheory Metric
open scoped Topology ContDiff

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Point → F} {K : Set ℂ} {t : ℂ} (hk : IsCompact K)

def total (K : Set ℂ) (f : Point → F) (s : ℂ) := ∫ z in K, f (s,z)

def Along (K : Set ℂ) (f : Point → F) (t : ℂ) : Prop := ∀ z ∈ K, Smooth f (t,z)

include hk in
theorem Along.near (h : Along K f t) : ∀ᶠ s in 𝓝 t, Along K f s := by
  apply hk.eventually_forall_of_forall_eventually
  exact fun z hz => (h z hz).near

include hk in
theorem Along.integrable (h : Along K f t) : IntegrableOn (fun z => f (t,z)) K :=
  ContinuousOn.integrableOn_compact hk fun z hz => (h z hz).spa.at.continuousAt.continuousWithinAt

theorem Along.derivative (h : Along K f t) : Along K (pderiv f) t := by
  intro z hz
  exact (h z hz).mono fun _ hy => (hy.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

include hk in
theorem Along.fromIntegral [CompleteSpace F] (h : Along K f t) :
    HasFDerivAt (total K f) (total K (pderiv f) t) t := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (h.near hk)
  have hc : ContinuousOn (pderiv f) (closedBall t r ×ˢ K) := fun x hx =>
    ((hs hx.1) x.2 hx.2).pderiv.continuousWithinAt
  obtain ⟨L,hL⟩ := ((isCompact_closedBall t r).prod hk).exists_bound_of_continuousOn hc
  have hm := ae_restrict_mem (μ := volume) hk.isClosed.measurableSet
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun s z => f (s,z))
    (F' := fun s z => pderiv f (s,z)) (bound := fun _ => L) (closedBall_mem_nhds t hr)
    ((h.near hk).mono fun _ hh => (hh.integrable hk).aestronglyMeasurable) (h.integrable hk)
    (h.derivative.integrable hk).aestronglyMeasurable (hm.mono fun z hz s hy => hL (s,z) ⟨hy,hz⟩)
    (integrableOn_const hk.measure_ne_top) (hm.mono fun z hz s hy => ((hs hy) z hz).hasFDerivAt)

include hk in
theorem Along.contDiff_total [CompleteSpace F] (h : Along K f t) (n : ℕ) :
    ContDiffAt ℝ n (total K f) t := by
  induction n generalizing F with
  | zero =>
    refine contDiffAt_zero.mpr ⟨_,h.near hk,fun y hy => ?_⟩
    exact (hy.fromIntegral hk).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨total K (pderiv f),⟨_,h.near hk,fun y hy => hy.fromIntegral hk⟩,ih h.derivative⟩

include hk in
theorem Along.smooth_total [CompleteSpace F] (h : Along K f t) : Smooth (total K f) t :=
  (h.near hk).mono fun _ hy => contDiffAt_infty.mpr fun n => hy.contDiff_total hk n

variable {a : Point → ℂ}

theorem Along.W (h : Along K a t) (v : Point × Point) : Along K (W v a) t := fun z hz => (h z hz).W v

include hk in
theorem W_total (h : Along K a t) (v : ℂ × ℂ) :
    W v (total K a) t = total K (W (par v) a) t := by
  have hd (w : ℂ) : D w (total K a) t = ∫ z in K, D (w,0) a (t,z) := by
    rw [D,(h.fromIntegral hk).fderiv,total,ContinuousLinearMap.integral_apply (h.derivative.integrable hk)]
    rfl
  have hi (w : ℂ) : IntegrableOn (fun z => D (w,0) a (t,z)) K :=
    Along.integrable hk (fun z hz => (h z hz).D _)
  change D v.1 (total K a) t + Complex.I * D v.2 (total K a) t =
    ∫ z in K, D (v.1,0) a (t,z) + Complex.I * D (v.2,0) a (t,z)
  rw [hd,hd,integral_add (hi _) ((hi _).const_mul _),integral_const_mul]

include hk in
theorem mixed_total (h : Along K a t) (v : ℂ × ℂ) :
    mixed v (total K a) t = total K (mixed (par v) a) t := by
  have he : W v (total K a) =ᶠ[𝓝 t] total K (W (par v) a) :=
    (h.near hk).mono fun _ hy => W_total hk hy v
  rw [mixed,W_congr _ he,W_total hk (h.W _),mixed,bar_par]

end
end ZilberPink.Energy.Dirichlet
