import ZilberPink.TrialSmoothDistortion
import ZilberPink.TrialSmoothMetric
import ZilberPink.TrialSmoothCartan

/-!
# One smoothing scale gives a uniform integral bound on every measurable subset
-/

/-!
## Integrating a density error supported in a compact set
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)
variable {D : Set ℂ} (B : Plateau D X.base)

theorem integrable (n : ℕ) (hi : IntegrableOn H.baseDensity X.base) :
    IntegrableOn (approx H B n).baseDensity X.base := by
  let T := tsupport B.f
  have hc : IsClosed T := isClosed_tsupport _
  have ht : IntegrableOn (approx H B n).baseDensity (X.base \ T) := by
    refine (hi.mono_set diff_subset).congr_fun ?_ (X.open_base.measurableSet.diff hc.measurableSet)
    intro z hz
    apply density_eq_of_near _ _ hz.1
    filter_upwards [hc.isOpen_compl.eventually_mem hz.2] with y hy p hp
    exact (approx_off H B n p (by rwa [hp])).symm
  exact (((approx H B n).integrableOn B.compact B.inside).union ht).mono_set (by
    intro z hz
    by_cases h : z ∈ T
    · exact Or.inl h
    exact Or.inr ⟨hz,h⟩)

theorem load_integrable {U : Set ℂ} (Q : Deformation U) (t : ℂ)
    (hi : IntegrableOn H.baseDensity X.base) : IntegrableOn (Q.load H t) X.base :=
  (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume X.open_base.measurableSet
    (fun z _ => ((Q.smooth t).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (Q.e t).injective.injOn _).mp (Q.integrable hi t)

theorem integral_bound {S T : Set ℂ} {g f : ℂ → ℝ} {δ : ℝ}
    (hs : MeasurableSet S) (hc : IsCompact T) (hg : IntegrableOn g S) (hf : IntegrableOn f S)
    (hδ : 0 ≤ δ) (he : ∀ z ∈ T, g z - f z ≤ δ) (ho : EqOn g f (S \ T)) :
    (∫ z in S, g z) ≤ (∫ z in S, f z) + volume.real T * δ := by
  have ht := hc.isClosed.measurableSet
  have hfin : volume T ≠ ⊤ := hc.measure_lt_top.ne
  have hsub : S ∩ T ⊆ T := inter_subset_right
  have hconst : IntegrableOn (fun _ : ℂ => δ) (S ∩ T) :=
    (integrableOn_const hfin).mono_set hsub
  have h : (∫ z in S ∩ T, g z - f z) ≤ ∫ _z in S ∩ T, δ :=
    setIntegral_mono_on ((hg.sub hf).mono_set inter_subset_left) hconst (hs.inter ht)
      (fun z hz => he z hz.2)
  rw [setIntegral_const,smul_eq_mul,integral_sub (hg.mono_set inter_subset_left)
    (hf.mono_set inter_subset_left)] at h
  have hm := mul_le_mul_of_nonneg_right (measureReal_mono hsub hfin) hδ
  have hout := setIntegral_congr_fun (μ := volume) (hs.diff ht) ho
  linarith only [h,hm,hout,integral_inter_add_diff ht hg,integral_inter_add_diff ht hf]


end
end ZilberPink.Energy.TrialSmooth

/-!
## Writing the moved density in two bounded directions on the fixed sheet
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)
variable {D : Set ℂ} (B : Plateau D X.base)

variable {U : Set ℂ} (Q : Deformation U) (t : ℂ) (L : Sheet X) {z : ℂ}

theorem load_sheet (hz : z ∈ L.region) :
    Q.load H t z = |(fderiv ℝ (Q.e t) z).det| *
      (cost H L z (direction Q t z 1) + cost H L z (direction Q t z Complex.I)) := by
  let f := Q.e t
  let M := H.value ∘ L.lift
  let T := moveSheet L f
  have ht : f z ∈ T.region := mem_image_of_mem _ hz
  have hh := ((Q.reference H t).local_lift T.lift ((T.cont _ ht).continuousAt (T.open_region.mem_nhds ht))
    ((T.open_region.eventually_mem ht).mono T.proj)).2.symm
  have hk : (Q.reference H t).value ∘ T.lift = M ∘ f.symm := rfl
  have hg : DifferentiableAt ℝ M (f.symm (f z)) := by
    rw [f.symm_apply_apply]
    exact (sheet_smooth H L hz).differentiableAt one_ne_zero
  have hd := fderiv_comp (f z) hg ((Q.inv t).differentiable (by simp) _)
  rw [f.symm_apply_apply] at hd
  unfold Deformation.load
  rw [hh,hk]
  apply congrArg (fun a : ℝ => |(fderiv ℝ f z).det| * a)
  change cartanSq (M (f.symm (f z))) (fderiv ℝ (M ∘ f.symm) (f z) 1) +
    cartanSq (M (f.symm (f z))) (fderiv ℝ (M ∘ f.symm) (f z) Complex.I) = _
  rw [f.symm_apply_apply]
  have h (v : ℂ) : cartanSq (M z) (fderiv ℝ (M ∘ f.symm) (f z) v) =
      cost H L z (direction Q t z v) :=
    congrArg (cartanSq (M z)) (DFunLike.congr_fun hd v)
  exact congrArg₂ (· + ·) (h 1) (h Complex.I)


theorem load_off (n : ℕ) (hz : z ∈ X.base) (hb : z ∉ tsupport B.f) :
    Q.load (approx H B n) t z = Q.load H t z := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  obtain ⟨T,ht,_⟩ := exists_sheet_at (X := X) p
  have he : z ∈ T.region := (show X.z p = z from congrArg Subtype.val hp) ▸ ht
  have h : (approx H B n).value ∘ T.lift =ᶠ[𝓝 z] H.value ∘ T.lift := by
    filter_upwards [T.open_region.eventually_mem he,(isClosed_tsupport _).isOpen_compl.eventually_mem hb] with y hy hv
    exact approx_off H B n _ (by rwa [T.proj y hy])
  have h₀ : (approx H B n).value (T.lift z) = H.value (T.lift z) := h.eq_of_nhds
  rw [load_sheet _ Q t T he,load_sheet _ Q t T he]
  simp only [cost,h₀,h.fderiv_eq]

theorem load_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (U : Set ℂ) (Q : Deformation U) t z,
      z ∈ tsupport B.f → Q.load (approx H B n) t z - Q.load H t z ≤ ε := by
  filter_upwards [cost_uniform H B B.compact B.inside (show 0 < ε/16 by positivity)] with n hn V R s y hy
  obtain ⟨T,ht,h⟩ := hn y hy
  rw [load_sheet _ R s T ht,load_sheet _ R s T ht,← mul_sub]

  have h₁ := h _ (direction_mem R s y 1 norm_one)
  have h₂ := h _ (direction_mem R s y Complex.I Complex.norm_I)
  calc
    _ ≤ |(fderiv ℝ (R.e s) y).det| * (ε/8) := mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (abs_nonneg _)
    _ ≤ 8*(ε/8) := mul_le_mul_of_nonneg_right (jacobian_le R s y) (by positivity)
    _ = ε := by ring

end
end ZilberPink.Energy.TrialSmooth

/-! ## A uniform bound on measurable subsets -/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)
variable {D : Set ℂ} (B : Plateau D X.base)

theorem total_uniform (hi : IntegrableOn H.baseDensity X.base) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (U : Set ℂ) (Q : Deformation U) (t : ℂ) (S : Set ℂ),
      MeasurableSet S → S ⊆ X.base →
        (Q.reference (approx H B n) t).total (Q.domains S t) ≤
        (Q.reference H t).total (Q.domains S t) + ε := by
  let a := volume.real (tsupport B.f)
  have ha : 0 ≤ a := measureReal_nonneg
  let δ := ε / (1+a)
  have hδ : 0 < δ := div_pos he (by linarith)
  have hε : a * δ ≤ ε := by
    have hd : δ * (1+a) = ε := div_mul_cancel₀ _ (by linarith)
    linarith only [hd,hδ]
  filter_upwards [load_uniform H B hδ] with n hn U Q t S hs hx
  rw [Q.total_load _ _ hs,Q.total_load _ _ hs]
  have hg := (load_integrable _ Q t (integrable H B n hi)).mono_set hx
  have hf := (load_integrable _ Q t hi).mono_set hx
  have hh := integral_bound hs B.compact hg hf hδ.le (hn U Q t)
    (fun z hz => load_off H B Q t n (hx hz.1) hz.2)
  exact hh.trans (by dsimp only [a] at hε; linarith only [hε])


end
end ZilberPink.Energy.TrialSmooth
