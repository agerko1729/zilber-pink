import ZilberPink.DirichletExhaustMetric
import ZilberPink.DirichletExhaustConvergence

/-!
# Clipping and blending preserve the limiting total energy
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology ComplexOrder MatrixOrder ContDiff
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {H K : FlatMetric X ρ}
    (hi : IntegrableOn H.baseDensity X.base) (hj : IntegrableOn K.baseDensity X.base)

include hi hj in
theorem clipped_integrable {s : ℝ} (hs : 0 < s) : IntegrableOn (clipped H K hs).baseDensity X.base := by
  have hm := X.open_base.measurableSet
  refine ((hi.const_mul 4).add (hj.const_mul 6)).mono'
    ((clipped H K hs).continuousOn_density.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [Real.norm_of_nonneg ((clipped H K hs).baseDensity_nonneg z)]
  exact clipped_le H K hs hz

include hi hj in
theorem total_clipped {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => (clipped H K (hs n)).total X.base) atTop (𝓝 (H.total X.base)) := by
  have hm := X.open_base.measurableSet
  refine tendsto_integral_of_dominated_convergence _ (fun n => (clipped_integrable hi hj (hs n)).1)
    ((hi.const_mul 4).add (hj.const_mul 6)) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem hm] with z hz
    rw [Real.norm_of_nonneg ((clipped H K (hs n)).baseDensity_nonneg z)]
    exact clipped_le H K (hs n) hz
  · exact (ae_restrict_mem hm).mono fun z hz => clipped_tendsto H K hs ht hz

def joined (H K : FlatMetric X ρ) (C : CutoffSequence X.base) (n : ℕ) : FlatMetric X ρ :=
  blended H K ((C.smooth n).of_le (by simp)) (C.bounds n)

theorem joined_outside (H K : FlatMetric X ρ) (C : CutoffSequence X.base) (n : ℕ) (p : Ω)
    (h : X.z p ∉ tsupport (C.ψ n)) : (joined H K C n).value p = K.value p := by
  change blend (C.ψ n (X.z p)) _ _ = _
  simp [blend,image_eq_zero_of_notMem_tsupport h]

theorem density_joined (H K : FlatMetric X ρ) (C : CutoffSequence X.base) {z : ℂ} (hz : z ∈ X.base) :
    ∀ᶠ n in atTop, (joined H K C n).baseDensity z = H.baseDensity z := by
  filter_upwards [C.one z hz] with n hn
  apply density_eq_of_near _ _ hz
  filter_upwards [hn] with w hw p hp
  change blend (C.ψ n (X.z p)) _ _ = _
  simp [blend,hp,hw]

include hi hj in
theorem total_joined (C : CutoffSequence X.base)
    {d b : ℝ} (hd : d ∈ Ioc 0 1) (hb : 0 ≤ b)
    (hl : ∀ p, d • K.value p ≤ H.value p) (hu : ∀ p, H.value p ≤ b • K.value p) :
    (∀ n, IntegrableOn (joined H K C n).baseDensity X.base) ∧
      Tendsto (fun n => (joined H K C n).total X.base) atTop (𝓝 (H.total X.base)) := by
  let B := 2 * blendCost r d b
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (blendCost_nonneg _ _ _)
  let c := fun z => 4 * (H.baseDensity z + K.baseDensity z)
  let e := fun n z => B * ‖fderiv ℝ (C.ψ n) z‖^2
  have hc : ContinuousOn c X.base := continuousOn_const.mul (H.continuousOn_density.add K.continuousOn_density)
  have h₀ : ∀ z, H.baseDensity z ≤ c z := fun z => by
    unfold c
    linarith only [H.baseDensity_nonneg z,K.baseDensity_nonneg z]
  refine integral_converges (b := e) X.open_base.measurableSet
    (fun n => (joined H K C n).continuousOn_density) hc ((hi.add hj).const_mul 4)
    (fun n => ((C.integrable n).const_mul B).integrableOn) (fun n => (joined H K C n).baseDensity_nonneg)
    (fun _ _ => mul_nonneg hB (sq_nonneg _)) (fun z => (H.baseDensity_nonneg z).trans (h₀ z)) ?_
    (fun z _ => h₀ z) ?_ ?_
  · intro n z hz
    exact blended_le H K ((C.smooth n).of_le (by simp)) (C.bounds n) hd hb hl hu hz
  · intro z hz
    exact tendsto_const_nhds.congr' ((density_joined H K C hz).mono fun _ h => h.symm)
  · simpa only [e,integral_const_mul,mul_zero] using C.small.const_mul B

end
end ZilberPink.Energy.Dirichlet
