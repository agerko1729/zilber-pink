import ZilberPink.BoundaryFamilyLink
import ZilberPink.RealizedFamilyHorizontal

/-! Continued frames have locally constant ratios wherever all
fiberwise returns are rational. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

theorem countable_constant {K : E → Mat r} (h : AnalyticAt ℂ K s) {T : Set (Mat r)} (ht : T.Countable)
    (hk : ∀ᶠ y in 𝓝 s, K y ∈ T) : ∀ᶠ y in 𝓝 s, K y = K s := by
  obtain ⟨R,hR,hh⟩ := Metric.mem_nhds_iff.mp (h.eventually_analyticAt.and hk)
  have hc : ContinuousOn K (Metric.ball s R) := fun _ hy => (hh hy).1.continuousAt.continuousWithinAt
  have hr : K '' Metric.ball s R ⊆ T := by rintro _ ⟨_,hy,rfl⟩;exact (hh hy).2
  exact Filter.mem_of_superset (Metric.ball_mem_nhds s hR) fun y hy =>
    ht.isTotallyDisconnected _ hr ((convex_ball s R).isPreconnected.image K hc)
      (mem_image_of_mem _ hy) (mem_image_of_mem _ (Metric.mem_ball_self hR))

theorem constant_ratio {K B : E → Mat r} (hK : AnalyticAt ℂ K s) (hB : AnalyticAt ℂ B s)
    (hd : (K s).det ≠ 0) (he : ∀ᶠ y in 𝓝 s, ∃ e : RationalChange r, B y = K y * e.l) :
    ∀ᶠ y in 𝓝 s, B y = K y * ((K s)⁻¹ * B s) := by
  have hi : ∀ᶠ y in 𝓝 s, (K y).det ≠ 0 := (continuous_id.matrix_det.continuousAt.comp hK.continuousAt).eventually_ne hd
  have hh : ∀ᶠ y in 𝓝 s, (K y)⁻¹ * B y ∈ Set.range RationalChange.l := by
    filter_upwards [he,hi] with y hy hn
    obtain ⟨e,h⟩ := hy
    exact ⟨e,by rw [h,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)]⟩
  have ht := countable_constant ((analytic_inv_family hK hd).fun_mul hB) (Set.countable_range _) hh
  filter_upwards [ht,hi] with y hy hn
  rw [←hy,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)]

def Branch (H : BoundaryFamily.Data E r) (U : E × ℂ → Mat r) (p : E × ℂ) :=
  AnalyticAt ℂ U p ∧ ∀ᶠ q in 𝓝 p, H.reaches q.1 q.2 (U q)

def ReturnLevel (H : BoundaryFamily.Data E r) (Γ : Subgroup (RationalChange r)) (s : E) :=
  ∀ᶠ y in 𝓝 s, Returns (H.D y) (H.coeff y) H.x (H.L y) Γ

theorem Branch.near {p : E × ℂ} (h : Branch H U p) : ∀ᶠ q in 𝓝 p, Branch H U q :=
  h.1.eventually_analyticAt.and (eventually_eventually_nhds.mpr h.2)

theorem Branch.det (h : Branch H U (s,z)) (hr : H.Regular s) : (U (s,z)).det ≠ 0 :=
  h.2.self_of_nhds.det hr.fibers.self_of_nhds.1 hr.det

theorem Branch.change (h : Branch H U (s,z)) (k : Branch H W (s,z)) (hr : H.Regular s) (ht : ReturnLevel H Γ s) :
    ∃ e ∈ Γ, ∀ᶠ p in 𝓝 (s,z), W p = U p * e.l := by
  have hh : ∀ᶠ p in 𝓝 (s,z), ∃ e ∈ Γ, W p = U p * e.l := by
    filter_upwards [h.2,k.2,(continuous_fst.tendsto (s,z)).eventually (hr.fibers.and ht)] with p hu hw he
    exact he.2.change he.1.1 hu hw
  obtain ⟨e,he,h₀⟩ := hh.self_of_nhds
  have hf := constant_ratio h.1 k.1 (h.det hr) (hh.mono fun _ ⟨e,_,he⟩ => ⟨e,he⟩)
  rw [h₀,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (h.det hr))] at hf
  exact ⟨e,he,hf⟩

theorem Branch.solves {P : Finset ℂ} (h : Branch H U (s,z)) (hr : H.Regular s)
    (ht : Returns (H.D s) (H.coeff s) H.x (H.L s) Γ) (hp : H.D s = punctured P) :
    LinearAt (H.coeff s) (fun t => U (s,t)) z := by
  let x : punctured P := ⟨H.x,hp ▸ hr.mem⟩
  let y : punctured P := ⟨z,hp ▸ h.2.self_of_nhds.2.1⟩
  have ha := hr.fibers.self_of_nhds.1
  rw [hp] at ht ha
  obtain ⟨K⟩ := RealizedFamily.exists_localFrame ha x (H.L s) y
  have hl : AnalyticAt ℂ (fun t => (s,t)) z := analyticAt_const.prod analyticAt_id
  have he : ∀ᶠ t in 𝓝 z, ∃ e : RationalChange r, U (s,t) = K.frame t * e.l := by
    filter_upwards [hl.continuousAt.eventually h.2,K.isOpen.eventually_mem K.center] with t ht' hk
    rw [Data.reaches,hp] at ht'
    obtain ⟨e,_,he⟩ := ht.change ha (K.reaches _ hk) ht'
    exact ⟨e,he⟩
  have hd := (K.reaches z K.center).det ha hr.det
  have hh := constant_ratio (K.analytic K.center) (h.1.comp_of_eq hl rfl) hd he
  let D := (K.frame z)⁻¹ * U (s,z)
  have hm : (fun t => U (s,t)) =ᶠ[𝓝 z] fun t => K.frame t * D := hh
  apply (((K.solves z K.center).mul_const D).congr_of_eventuallyEq hm).congr_deriv
  rw [mul_assoc]
  exact congrArg (H.coeff s z * ·) hm.self_of_nhds.symm

end
end ZilberPink.Fuchsian.TotalFamily
