import ZilberPink.DirichletHarmonicChange
import ZilberPink.DirichletStokes
import ZilberPink.DirichletBoundaryEnergy

/-!
# Comparison with a harmonic metric in local frames
-/

/-!
## Integration of a lower bound by divergence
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

/-! ## Comparing energies -/

namespace ZilberPink.Energy.Dirichlet.Comparison

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff
noncomputable section

structure Pair (r : ℕ) (S : Set ℂ) where
  H : ℂ → ℂ → Mat r
  K : ℂ → ℂ → Mat r
  metric : ∀ z ∈ S, MetricGerm (H z) z
  smooth : ∀ z ∈ S, ContDiffAt ℝ 1 (K z) z
  positive : ∀ z ∈ S, ∀ᶠ y in 𝓝 z, (K z y).PosDef
  transition : ∀ z ∈ S, ∀ᶠ y in 𝓝 z, ∃ T : Mat r, IsUnit T.det ∧
    H y =ᶠ[𝓝 y] pull T ∘ H z ∧ K y =ᶠ[𝓝 y] pull T ∘ K z
  boundary : ∀ z ∈ frontier S, H z z = K z z
  harmonic : ∀ z ∈ interior S, tension (H z) z = 0

namespace Pair

variable {r : ℕ} {S : Set ℂ} (P : Pair r S) {z : ℂ}

def f (s : ℝ) (z : ℂ) := rate s (P.H z) (P.K z) 1 z + rate s (P.H z) (P.K z) Complex.I z

def g (s : ℝ) (v z : ℂ) := flux s (P.H z) (P.K z) v z

theorem smoothH (hz : z ∈ S) : ContDiffAt ℝ 1 (P.H z) z := (P.metric z hz).smooth.at.of_le (by simp)

theorem locally (hz : z ∈ S) : ∀ᶠ y in 𝓝 z, ∀ s v,
    P.g s v y = flux s (P.H z) (P.K z) v y ∧ rate s (P.H y) (P.K y) v y = rate s (P.H z) (P.K z) v y := by
  filter_upwards [P.transition z hz,(P.metric z hz).smooth.near,(P.smooth z hz).eventually (by simp)]
    with y hy hh hk s v
  obtain ⟨T,ht,he,hf⟩ := hy
  exact invariant ht hh.diff (hk.differentiableAt one_ne_zero) he hf s v

theorem continuous_f (s : ℝ) (hs : s ∈ Icc 0 1) (z : ℂ) (hz : z ∈ S) :
    ContinuousAt (Function.uncurry P.f) (s,z) := by
  have h (v : ℂ) := continuous_pair_rate (P.smoothH hz) (P.smooth z hz)
    (P.metric z hz).positive.self_of_nhds (P.positive z hz).self_of_nhds hs v
  refine ((h 1).add (h Complex.I)).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd (s,z)).eventually (P.locally hz)] with p hp
  exact congrArg₂ (· + ·) (hp p.1 1).2 (hp p.1 Complex.I).2

theorem smooth_g (s : ℝ) (hs : s ∈ Icc 0 1) (v z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ 1 (P.g s v) z :=
  (smooth_flux (P.metric z hz) (P.smooth z hz) (P.positive z hz).self_of_nhds hs v).congr_of_eventuallyEq
    ((P.locally hz).mono fun _ h => (h s v).1)

theorem zero_g (s : ℝ) (v z : ℂ) (hz : z ∈ frontier S) : P.g s v z = 0 := by
  simp only [g,flux,testField,test,right,left,P.boundary z hz,sub_self,mul_zero,trace_zero,Complex.zero_re]

theorem lower_g (s : ℝ) (hs : s ∈ Ioc 0 1) (z : ℂ) (hz : z ∈ interior S) :
    2 * (D 1 (P.g s 1) z + D Complex.I (P.g s Complex.I) z) ≤ P.f s z := by
  have hy := interior_subset hz
  have he (v : ℂ) : D v (P.g s v) z = D v (flux s (P.H z) (P.K z) v) z := by
    have ht : P.g s v =ᶠ[𝓝 z] flux s (P.H z) (P.K z) v := (P.locally hy).mono fun _ h => (h s v).1
    exact DFunLike.congr_fun ht.fderiv_eq v
  rw [he,he]
  exact differential_bound (P.metric z hy) (P.smooth z hy) (P.positive z hy) hs (P.harmonic z hz)

theorem energy_nonneg (hc : IsCompact S) (hn : volume (frontier S) = 0) :
    0 ≤ ∫ z in S, Hermitian.density (P.K z) z - Hermitian.density (P.H z) z := by
  have h := integral_nonneg_of_divergence hc hn P.continuous_f P.smooth_g P.zero_g P.lower_g
  refine h.trans_eq (setIntegral_congr_fun hc.isClosed.measurableSet ?_)
  exact fun z hz => integral_pair_rate (P.smoothH hz) (P.smooth z hz) (P.metric z hz).positive (P.positive z hz)

end Pair
end
end ZilberPink.Energy.Dirichlet.Comparison
