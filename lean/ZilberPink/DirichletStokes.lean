import ZilberPink.DirichletDerivatives

/-!
# Integration of a divergence with zero boundary values

A smooth scalar field vanishing on the frontier has a
Lipschitz extension by zero. This suffices for integration
by parts even when its normal derivative jumps there.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set Metric MeasureTheory Function
open scoped Topology ContDiff

noncomputable section

variable {K : Set ℂ} {f : ℂ → ℝ}

private theorem indicator_lip (hk : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 1 f z)
    (hz : ∀ z ∈ frontier K, f z = 0) : ∃ L, LipschitzWith L (K.indicator f) := by
  have hl : LocallyLipschitzOn K f := by
    intro z hy
    obtain ⟨L,U,hU,hL⟩ := (hf z hy).exists_lipschitzOnWith
    exact ⟨L,U,nhdsWithin_le_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
  have hh (x y : ℂ) (hx : x ∈ K) (hy : y ∉ K) :
      dist (K.indicator f x) (K.indicator f y) ≤ L * dist x y := by
    obtain ⟨z,hb,he⟩ := hk.exists_mem_frontier_infDist_compl_eq_dist hx
    rw [indicator_of_mem hx,indicator_of_notMem hy,← hz z hb]
    exact (hL.dist_le_mul x hx z (hk.isClosed.frontier_subset hb)).trans
      (mul_le_mul_of_nonneg_left (he.symm.le.trans (infDist_le_dist_of_mem hy)) L.coe_nonneg)
  refine ⟨L,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · rw [indicator_of_mem hx,indicator_of_mem hy]
      exact hL.dist_le_mul x hx y hy
    exact hh x y hx hy
  by_cases hy : y ∈ K
  · rw [dist_comm,dist_comm x y]
    exact hh y x hy hx
  rw [indicator_of_notMem hx,indicator_of_notMem hy,dist_self]
  positivity

theorem integral_real_deriv_zero (hk : IsCompact K) (hb : volume (frontier K) = 0)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 1 f z) (hz : ∀ z ∈ frontier K, f z = 0) (v : ℂ) :
    (∫ z in K, D v f z) = 0 := by
  obtain ⟨L,hL⟩ := indicator_lip hk hf hz
  let q := K.indicator f
  have hs : tsupport q ⊆ K := closure_minimal support_indicator_subset hk.isClosed
  have hi := Weak.directional_parts isOpen_univ hk (subset_univ K)
    (u := fun _ => 1) (q := q) ((LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn)
    hL.locallyLipschitz.locallyLipschitzOn hs v
  simp only [Weak.partialDeriv,fderiv_const_apply,ContinuousLinearMap.zero_apply,zero_mul,mul_one,
    integral_zero,zero_eq_neg] at hi
  rw [← hi]
  apply integral_congr_ae
  have hn : ∀ᵐ z : ℂ ∂volume, z ∉ frontier K := by simpa only [ae_iff,not_not,setOf_mem_eq] using hb
  filter_upwards [ae_restrict_mem hk.isClosed.measurableSet,ae_restrict_of_ae hn] with z hy hn
  have he : q =ᶠ[𝓝 z] f := by
    have ht : z ∈ interior K := by
      by_contra hy'
      exact hn ⟨subset_closure hy,hy'⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with x hx
    exact indicator_of_mem hx _
  simp only [D,he.fderiv_eq]

theorem integral_D_zero {f : ℂ → ℂ} (hk : IsCompact K) (hb : volume (frontier K) = 0)
    (hf : ∀ z ∈ K, Smooth f z) (hz : ∀ z ∈ frontier K, f z = 0) (v : ℂ) :
    (∫ z in K, D v f z) = 0 := by
  have hi : IntegrableOn (D v f) K :=
    ContinuousOn.integrableOn_compact hk fun z hy => ((hf z hy).D v).at.continuousAt.continuousWithinAt
  have hh (L : ℂ →L[ℝ] ℝ) : L (∫ z in K, D v f z) = 0 := by
    rw [← L.integral_comp_comm hi]
    have hs (z : ℂ) (hy : z ∈ K) : ContDiffAt ℝ 1 (L ∘ f) z :=
      L.contDiff.contDiffAt.comp z ((hf z hy).at.of_le (by simp))
    have ht (z : ℂ) (hy : z ∈ frontier K) : (L ∘ f) z = 0 := by simp [hz z hy]
    rw [← integral_real_deriv_zero hk hb hs ht v]
    apply setIntegral_congr_fun hk.isClosed.measurableSet
    intro z hy
    simp only [D,(L.hasFDerivAt.comp z (hf z hy).diff.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  exact Complex.ext (hh Complex.reCLM) (hh Complex.imCLM)

theorem integral_W_zero {f : ℂ → ℂ} (hk : IsCompact K) (hb : volume (frontier K) = 0)
    (hf : ∀ z ∈ K, Smooth f z) (hz : ∀ z ∈ frontier K, f z = 0) (v : ℂ × ℂ) :
    (∫ z in K, W v f z) = 0 := by
  have hi (a : ℂ) : IntegrableOn (D a f) K :=
    ContinuousOn.integrableOn_compact hk fun z hy => ((hf z hy).D a).at.continuousAt.continuousWithinAt
  change (∫ z in K, D v.1 f z + Complex.I * D v.2 f z) = _
  rw [integral_add (hi _) ((hi _).const_mul _),integral_const_mul,
    integral_D_zero hk hb hf hz,integral_D_zero hk hb hf hz,mul_zero,add_zero]

end
end ZilberPink.Energy.Dirichlet
