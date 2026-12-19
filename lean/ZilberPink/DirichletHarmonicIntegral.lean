import ZilberPink.DirichletStokes
import ZilberPink.DirichletBoundaryEnergy

/-!
# Integration of a lower bound by divergence
-/

namespace ZilberPink.Energy.Dirichlet.Comparison

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {S : Set ℂ} {f : ℝ → ℂ → ℝ} {g : ℝ → ℂ → ℂ → ℝ}

theorem integral_nonneg_of_divergence (hc : IsCompact S) (hn : volume (frontier S) = 0)
    (hf : ∀ s ∈ Icc 0 1, ∀ z ∈ S, ContinuousAt (Function.uncurry f) (s,z))
    (hg : ∀ s ∈ Icc 0 1, ∀ v z, z ∈ S → ContDiffAt ℝ 1 (g s v) z)
    (hb : ∀ s v z, z ∈ frontier S → g s v z = 0)
    (he : ∀ s ∈ Ioc 0 1, ∀ z ∈ interior S, 2 * (D 1 (g s 1) z + D Complex.I (g s Complex.I) z) ≤ f s z) :
    0 ≤ ∫ z in S, ∫ s in Ioc (0:ℝ) 1, f s z := by
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    have hh : ContinuousOn (Function.uncurry f) (Icc (0:ℝ) 1 ×ˢ S) :=
      fun p hp => (hf _ hp.1 _ hp.2).continuousWithinAt
    exact (hh.integrableOn_compact (isCompact_Icc.prod hc)).mono_set fun _ h => ⟨Ioc_subset_Icc_self h.1,h.2⟩
  rw [← integral_integral_swap hi]
  refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
  have ha := Ioc_subset_Icc_self hs
  have hF : IntegrableOn (f s) S :=
    ContinuousOn.integrableOn_compact hc fun z hz =>
      ((hf s ha z hz).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hG (v : ℂ) : IntegrableOn (D v (g s v)) S :=
    ContinuousOn.integrableOn_compact hc fun z hz =>
      (((hg s ha v z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hu := integral_mono_ae (((hG 1).add (hG Complex.I)).const_mul 2) hF
    ((Trial.interior_ae hc hn).mono (he s hs))
  have hz (v : ℂ) := integral_real_deriv_zero hc hn (hg s ha v) (hb s v) v
  simpa only [Pi.add_apply,integral_const_mul,integral_add (hG 1) (hG Complex.I),hz,add_zero,mul_zero] using hu

end
end ZilberPink.Energy.Dirichlet.Comparison
