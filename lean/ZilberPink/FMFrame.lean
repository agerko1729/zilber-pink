import ZilberPink.FMArc
import ZilberPink.ShiftFrame
import ZilberPink.FlagSlice
import ZilberPink.LocalLattice

/-!
# Maximizing vectors in a holomorphic family of flags

Use lowering coordinates to extend a vector with unchanged
projection onto the central step. If the higher layers are
fixed, the extension stays in the desired Hodge layer.
-/

namespace ZilberPink.Coordinates.FiniteMonodromy

open Set Filter Metric Matrix
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec d → Mat r}

private theorem const_of_lines {f : Vec d → Vec r} (hf : AnalyticAt ℂ f 0)
    (he : ∀ v : Vec d, ∀ᶠ z : ℂ in 𝓝 0, f (z • v) = f 0) : ∀ᶠ t in 𝓝 0, f t = f 0 := by
  obtain ⟨ε, hε, hu⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds _ hε] with v hv
  let g := fun z : ℂ => f (z • v)
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := by
    intro z hz
    have h : ‖z‖ ≤ 1 := by simpa using hz
    have hi : z • v ∈ ball 0 ε := by
      simp only [mem_ball, dist_zero_right, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg v) h).trans_lt (by simpa using hv)
    exact (hu hi).comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
  have h : g 1 = f 0 := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_closedBall 0 1).isPreconnected (by simp) (he v) (by simp)
  simpa only [g, one_smul] using h

private theorem radial_deriv (v : Vec d) (z : ℂ) (u : Vec r)
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) (z • v)) :
    deriv (fun b : ℂ => (F (b • v)).mulVec u) z =
      (tangent (fun t => F (z • v + t)) v).mulVec u := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun b : ℂ => ∑ j, F (b • v) i j * u j)
    (∑ j, tangent (fun t => F (z • v + t)) v i j * u j) z
  apply HasDerivAt.fun_sum
  intro j _
  have hl : HasDerivAt (fun b : ℂ => b • v) v z := by simpa using (hasDerivAt_id' z).smul_const v
  have hd := (hF i j).differentiableAt.hasFDerivAt.comp_hasDerivAt z hl
  have ht : tangent (fun t => F (z • v + t)) v i j = fderiv ℂ (fun t => F t i j) (z • v) v := by
    unfold tangent
    rw [fderiv_comp_add_left (f := fun t => F t i j), add_zero]
  rw [ht]
  exact hd.mul_const _

private theorem horizontal_mulVec (h : HorizontalFrame a H F) (v : Vec d) (u : Vec r)
    (hu : ∀ i, a i ≠ p → u i = 0) :
    (tangent F v).mulVec u ∈ step a (F 0) (p - 1) := by
  have hd := h.flags.self_of_nhds.1
  apply (mem_columns hd _ _).mpr
  intro i hi
  rw [mulVec_mulVec]
  change (∑ j, ((F 0)⁻¹ * tangent F v) i j * u j) = 0
  apply Finset.sum_eq_zero
  intro j _
  change ((F 0)⁻¹ * tangent F v) i j * u j = 0
  by_cases hj : a j = p
  · have hz : ((F 0)⁻¹ * tangent F v) i j = 0 :=
      (mem_columns hd _ _).mp (h.horizontal v j) i (by rwa [hj])
    rw [hz, zero_mul]
  rw [hu j hj, mul_zero]

private theorem lower_mulVec {B R : Mat r} {u : Vec r}
    (hr : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j) (hu : ∀ i, a i ≠ p → u i = 0) :
    (B * R).mulVec u - B.mulVec u ∈ columnSpace B {i | a i < p} := by
  refine ⟨R.mulVec u - u, ?_, by rw [mulVec_sub, mulVec_mulVec]⟩
  intro i hi
  change ¬ a i < p at hi
  apply sub_eq_zero.mpr
  suffices hh : R.mulVec u i = (1 : Mat r).mulVec u i by simpa only [one_mulVec] using hh
  change (∑ j, R i j * u j) = ∑ j, (1 : Mat r) i j * u j
  apply Finset.sum_congr rfl
  intro j _
  change R i j * u j = (1 : Mat r) i j * u j
  by_cases he : a j = p
  · rw [hr _ _ (by omega)]
  rw [hu _ he, mul_zero, mul_zero]

theorem frame_stationary (h : HorizontalFrame a H F) (h₀ : F 0 = H 0)
    (ht : ∀ᶠ t in 𝓝 0, HorizontalFrame a (fun u => H (t + u)) (fun u => F (t + u)))
    (hl : ∀ᶠ t in 𝓝 0, ∃ R : Mat r, F t = H 0 * R ∧ ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (hb : ∀ᶠ t in 𝓝 0, Polarized w a Q (H t) ∧ ∀ q, p < q → piece a (H t) q ⊆ piece a (H 0) q)
    {L : Vec r →L[ℂ] ℂ} {m : ℝ} (hm : 0 < m)
    (hu : ∀ᶠ t in 𝓝 0, ∀ v ∈ piece a (H t) p, ‖L v‖ ^ 2 ≤ m * energy w p Q v)
    {v : Vec r} (hv : v ∈ piece a (H 0) p) (heq : ‖L v‖ ^ 2 = m * energy w p Q v) :
    ∀ᶠ t in 𝓝 0, v ∈ piece a (H t) p := by
  obtain ⟨u, hs, he⟩ := hv
  let f := fun t => (F t).mulVec u
  have hf₀ : f 0 = v := by rw [show f 0 = (F 0).mulVec u from rfl, h₀, he]
  have hv : v ∈ piece a (H 0) p := ⟨u, hs, he⟩
  have hB := hb.self_of_nhds.1
  have hd : ∀ᶠ t in 𝓝 0, f t - v ∈ columnSpace (H 0) {i | a i < p} := by
    filter_upwards [hl] with t ht
    obtain ⟨R, hR, hh⟩ := ht
    rw [show f t = (F t).mulVec u from rfl, hR, ← he]
    exact lower_mulVec hh hs
  have hp : ∀ᶠ t in 𝓝 0, f t ∈ piece a (H t) p := by
    filter_upwards [hd, h.flags, hb] with t hd ht hb
    apply piece_of_fixed_above hB hb.1 hb.2
    · rw [← ht.2]
      exact piece_le_step le_rfl ⟨u, hs, rfl⟩
    intro j hj
    have hd' := (mem_columns hB.basis _ _).mp hd j hj.not_gt
    rw [mulVec_sub, Pi.sub_apply, sub_eq_zero] at hd'
    exact hd'.trans ((mem_columns hB.basis _ _).mp hv j hj.ne')
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i =>
    show AnalyticAt ℂ (fun t => ∑ j, F t i j * u j) 0 from
      Finset.analyticAt_fun_sum _ fun j _ => (h.analytic i j).fun_mul analyticAt_const
  have hF : AnalyticAt ℂ F 0 :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (h.analytic i)
  have hc : ∀ᶠ t in 𝓝 0, f t = f 0 := by
    apply const_of_lines hf
    intro b
    let l := fun z : ℂ => z • b
    have hla : AnalyticAt ℂ l 0 := analyticAt_id.smul analyticAt_const
    have hl₀ : l 0 = 0 := zero_smul _ _
    have hl' : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [hl₀] using hla.continuousAt.tendsto
    have hF₀ : (F ∘ l) 0 = H 0 := by rw [Function.comp_apply, hl₀, h₀]
    have hv₀ : (f ∘ l) 0 = v := by rw [Function.comp_apply, hl₀, hf₀]
    have hdiff : ∀ᶠ z in 𝓝 0, deriv (f ∘ l) z ∈ step a ((F ∘ l) z) (p - 1) := by
      filter_upwards [hl'.eventually hF.eventually_analyticAt, hl'.eventually ht] with z hz hhz
      have he := horizontal_mulVec hhz b u hs
      simp only [add_zero] at he
      change deriv (fun c : ℂ => (F (c • b)).mulVec u) z ∈ step a (F (l z)) (p - 1)
      rw [radial_deriv b z u (fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hz i))]
      exact he
    have hlower : ∀ᶠ z in 𝓝 0, (f ∘ l) z - (f ∘ l) 0 ∈ columnSpace ((F ∘ l) 0) {i | a i < p} := by
      rw [hF₀, hv₀]
      exact hl'.eventually hd
    have hmax : ∀ᶠ z in 𝓝 0, ‖L ((f ∘ l) z)‖ ^ 2 ≤ m * energy w p Q ((f ∘ l) z) :=
      hl'.eventually ((hu.and hp).mono fun _ h => h.1 _ h.2)
    have hstat := arc_stationary (hf.comp_of_eq hla hl₀) (hF.comp_of_eq hla hl₀).continuousAt
      (hF₀.symm ▸ hB) (by rwa [hF₀, hv₀]) hlower hdiff hm hmax (by rwa [hv₀])
    simpa only [Function.comp_apply, hl₀] using hstat
  filter_upwards [hc, hp] with t ht hp
  rwa [ht, hf₀] at hp

end ZilberPink.Coordinates.FiniteMonodromy
