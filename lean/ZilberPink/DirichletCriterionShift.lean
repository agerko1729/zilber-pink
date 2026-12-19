import ZilberPink.DirichletFlux

/-!
# A positive regularization of stationary energies

Individual truncations may have zero energy. Adding a
positive constant preserves the variation inequality.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {r : ℕ} {K : Set ℂ} {t : ℂ} {e : ℂ → ℝ}

theorem Family.lap_nonneg (P : Family r K t) : 0 ≤ Weak.lap P.energy t := by
  have ht : 0 ≤ (total K P.second t).re := by
    change 0 ≤ Complex.reCLM (∫ z in K, P.second (t,z))
    rw [← Complex.reCLM.integral_comp_comm (P.second_smooth.integrable P.compact)]
    apply integral_nonneg_of_ae
    filter_upwards [P.interior_ae] with z hz
    simpa using P.estimate hz 0
  rwa [← P.mixed_energy,mixed_cx P.energy_smooth,Complex.ofReal_re] at ht

theorem StationaryAt.lap_nonneg (h : StationaryAt e t) : 0 ≤ Weak.lap e t := by
  obtain ⟨r,K,P,he⟩ := h
  have hv (v : ℂ) : Weak.partialDeriv v e =ᶠ[𝓝 t] Weak.partialDeriv v P.energy :=
    (eventually_eventually_nhds.mpr he).mono fun _ hy => congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (show e =ᶠ[𝓝 _] P.energy from hy).fderiv_eq
  have hs (v : ℂ) : Weak.partialDeriv v (Weak.partialDeriv v e) t =
      Weak.partialDeriv v (Weak.partialDeriv v P.energy) t := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hv v).fderiv_eq
  simpa only [Weak.lap,hs] using P.lap_nonneg

theorem StationaryAt.variation_shift (h : StationaryAt e t) (he : ∀ᶠ s in 𝓝 t, 0 ≤ e s) {c : ℝ} (hc : 0 < c) :
    let g := fun s => e s + c
    0 < g t ∧ ContDiffAt ℝ 2 g t ∧
      2 * (Weak.partialDeriv 1 g t ^ 2 + Weak.partialDeriv Complex.I g t ^ 2) ≤ g t * Weak.lap g t := by
  let g := fun s => e s + c
  have ht := he.self_of_nhds
  have hp := add_pos_of_nonneg_of_pos ht hc
  refine ⟨hp,(h.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).add contDiffAt_const,?_⟩
  have hv (v : ℂ) : Weak.partialDeriv v g = Weak.partialDeriv v e := by
    funext s
    simp only [g,Weak.partialDeriv,fderiv_add_const]
  have hl : Weak.lap g t = Weak.lap e t := by simp only [Weak.lap,hv]
  change 2 * (Weak.partialDeriv 1 g t ^ 2 + Weak.partialDeriv Complex.I g t ^ 2) ≤ g t * Weak.lap g t
  rw [hv,hv,hl]
  rcases ht.eq_or_lt with ht|ht
  · have hm : IsLocalMin e t := he.mono fun _ hs => ht.symm.le.trans hs
    have hh (v : ℂ) : Weak.partialDeriv v e t = 0 := by rw [Weak.partialDeriv,hm.fderiv_eq_zero]; rfl
    simp only [hh,zero_pow two_ne_zero,add_zero,mul_zero]
    exact mul_nonneg hp.le h.lap_nonneg
  exact (h.variation_inequality ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.le) h.lap_nonneg)

def StationaryApprox (U : Set ℂ) (e : ℂ → ℝ) : Prop :=
  ∃ E : ℕ → ℂ → ℝ, (∀ n z, z ∈ U → 0 ≤ E n z ∧ StationaryAt (E n) z) ∧
    (∀ z ∈ U, Tendsto (fun n => E n z) atTop (𝓝 (e z)))

theorem StationaryApprox.variation {U : Set ℂ} (h : StationaryApprox U e) (hu : IsOpen U) :
    ∃ E : ℕ → ℂ → ℝ, (∀ n, Measurable (E n)) ∧
      (∀ n z, z ∈ U → 0 < E n z ∧ ContDiffAt ℝ 2 (E n) z ∧
        2 * (Weak.partialDeriv 1 (E n) z ^ 2 + Weak.partialDeriv Complex.I (E n) z ^ 2) ≤
          E n z * Weak.lap (E n) z) ∧ (∀ z ∈ U, Tendsto (fun n => E n z) atTop (𝓝 (e z))) := by
  classical
  obtain ⟨E,hE,ht⟩ := h
  let G := fun n => U.indicator (E n)
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n z => G n z + δ n,?_,?_,?_⟩
  · intro n
    have hc : ContinuousOn (E n) U := fun z hz => (hE n z hz).2.smooth.continuousAt.continuousWithinAt
    exact (hc.measurable_piecewise continuousOn_const hu.measurableSet).add_const _
  · intro n z hz
    have heq : G n =ᶠ[𝓝 z] E n := mem_of_superset (hu.mem_nhds hz) fun _ hy => indicator_of_mem hy _
    have hs := (hE n z hz).2.congr heq
    have hn : ∀ᶠ y in 𝓝 z, 0 ≤ G n y := by
      filter_upwards [hu.eventually_mem hz,heq] with y hy h'
      rw [h']
      exact (hE n y hy).1
    exact hs.variation_shift hn (hδ n)
  intro z hz
  simpa only [G,indicator_of_mem hz,add_zero] using (ht z hz).add hlim

theorem StationaryApprox.laplacian {U : Set ℂ} (h : StationaryApprox U e) (hu : IsOpen U)
    (he : LocallyLipschitzOn U e) (hm : Measurable e) (hp : ∀ z ∈ U, 0 < e z) :
    ∃ m, Weak.Laplacian U (Weak.reciprocal ∘ e) m := by
  obtain ⟨E,hE,hv,ht⟩ := h.variation hu
  obtain ⟨m,hh,_⟩ := Weak.flux_of_variation_limit hu he hm hp hE (fun n z hz => (hv n z hz).1)
    (fun n z hz => (hv n z hz).2.1) (fun n z hz => (hv n z hz).2.2) ht
  exact ⟨m,hh⟩

end
end ZilberPink.Energy.Dirichlet
