import ZilberPink.TrialSmoothDistortion
import ZilberPink.TrialSmoothMetric

/-!
# Integrating a density error supported in a compact set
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
