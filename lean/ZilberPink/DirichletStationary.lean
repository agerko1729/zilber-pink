import ZilberPink.DirichletProbe
import ZilberPink.DirichletTension
import ZilberPink.DirichletVariation

/-!
# First variation under a compactly supported perturbation
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff

noncomputable section

variable {r : ℕ} {K : Set ℂ} {t : ℂ} {G : Point → Mat r}

theorem variation_of_flatEnergy (hk : IsCompact K) (hb : volume (frontier K) = 0)
    (hm : ∀ z ∈ K, MetricGerm G (t,z)) (hz : ∀ z ∈ frontier K, speed G T (t,z) = 0) :
    W hol (cx (flatEnergy K G)) t =
      -2 * ∫ z in K, trPair (tension (fun w => G (t,w)) z) (speed G T (t,z)) := by
  have ha : Along K (fluxA G T Z) t := fun z h => (hm z h).fluxA _ _
  have hc : Along K (fluxB G T Z) t := fun z h => (hm z h).fluxB _ _
  have hA : total K (W Z (fluxA G T Z)) t = 0 :=
    total_spa_zero hk hb ha (fun z hy => by rw [fluxA,current,hz z hy,zero_trPair]) hol
  have hB : total K (W (bar Z) (fluxB G T Z)) t = 0 := by
    rw [show bar Z = spa (bar hol) from bar_spa hol]
    exact total_spa_zero hk hb hc (fun z hy => by rw [fluxB,current,hz z hy,trPair_zero]) _
  have hd : Along K (area G Z) t := fun z h => (hm z h).area Z
  have he : cx (flatEnergy K G) =ᶠ[𝓝 t] total K (area G Z) := complex_flatEnergy hk hm
  rw [W_congr _ he,W_total hk hd,← integral_const_mul]
  have heq := total_sub hk ((hd.W T).sub (ha.W Z)) (hc.W (bar Z))
  rw [total_sub hk (hd.W T) (ha.W Z),hA,hB,sub_zero,sub_zero] at heq
  change total K (W T (area G Z)) t = _
  rw [← heq]
  refine setIntegral_congr_fun hk.isClosed.measurableSet fun z hy => ?_
  simp only [Pi.sub_apply,W_area_tension (hm z hy)]
  ring

theorem W_flatEnergy_min (hk : IsCompact K) (hm : ∀ z ∈ K, MetricGerm G (t,z))
    (h : IsLocalMin (flatEnergy K G) t) : W hol (cx (flatEnergy K G)) t = 0 := by
  have hs : Along K (area G Z) t := fun z hz => (hm z hz).area Z
  have he : flatEnergy K G =ᶠ[𝓝 t] Complex.reCLM ∘ total K (area G Z) :=
    (complex_flatEnergy hk hm).mono fun _ hh => congrArg Complex.re hh
  have hf : Smooth (flatEnergy K G) t := by
    filter_upwards [eventually_eventually_nhds.mpr he,hs.smooth_total hk] with y hy hd
    exact (Complex.reCLM.contDiff.contDiffAt.comp y hd).congr_of_eventuallyEq hy
  rw [W_cx hf]
  simp only [Weak.partialDeriv,h.fderiv_eq_zero,ContinuousLinearMap.zero_apply,neg_zero]
  rfl

theorem integral_tension_probe {H : ℂ → Mat r} (hk : IsCompact K) (hb : volume (frontier K) = 0)
    (hm : ∀ z ∈ K, MetricGerm H z) (A : Mat r) {b : ℂ → ℝ} (hs : ContDiff ℝ ∞ b)
    (hz : ∀ z ∈ frontier K, b z = 0)
    (hl : IsLocalMin (flatEnergy K (probe H A b)) 0) :
    (∫ z in K, (b z:ℂ) * trPair (tension H z) A) = 0 := by
  have hg (z : ℂ) (hy : z ∈ K) := (hm z hy).probe A hs
  have hv (z : ℂ) (hy : z ∈ frontier K) : speed (probe H A b) T (0,z) = 0 := by
    rw [speed_probe A (hm z (hk.isClosed.frontier_subset hy)) hs,hz z hy,Complex.ofReal_zero,mul_zero,zero_smul]
  have ht := variation_of_flatEnergy hk hb hg hv
  rw [W_flatEnergy_min hk hg hl] at ht
  have hd : (fun w => probe H A b (0,w)) = H := funext (probe_zero A)
  rw [hd] at ht
  have he : (∫ z in K, trPair (tension H z) (speed (probe H A b) T (0,z))) =
      2 * ∫ z in K, (b z:ℂ) * trPair (tension H z) A := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hk.isClosed.measurableSet fun z hy => ?_
    dsimp only
    rw [speed_probe A (hm z hy) hs,trPair_smul,mul_assoc]
  rw [he] at ht
  linear_combination ht / 4

end
end ZilberPink.Energy.Dirichlet
